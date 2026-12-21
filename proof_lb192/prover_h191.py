# Copyright (c) 2026 Marek Thomas van der Hoeven (operating as tightbound.ai).
# Licensed under Part B of LICENSE (Non-Commercial Academic Research & Verification License;
# source-available, not an OSI open-source license). See ../LICENSE for full terms.
"""Clean-room exact lower-bound verification primitives for Brandimarte mk10 (H = 191).

Implements the mathematical components described in the accompanying preprint:
- Domain and unary energetic head/tail propagation (`run_domain_propagation`).
- Zero-auxiliary dominated linear profile enumeration (`enumerate_profiles_compact_linear`).
- Necessary profile filters: joint prefix/suffix contention (`joint_prefix_suffix_filter`),
  profile-induced head/tail bounds (`profile_induced_head_tail_filter`), and unary interval
  0-1 routing prefilter (`profile_unary_interval_prefilter`).
- Pure-Boolean machine time-flow SAT encoding with cumulative order-encoded job precedences
  (`build_boolean_flow_model`), supporting both:
    * Full-horizon exact models (`2 * W > H`) with optional bidirectional idle-support
      normalization (`normalize_schedule_bidirectional`, `use_bidirectional_norm=True`), and
    * Short-window relaxations (`2 * W <= H`, e.g., `H = 191, W = 62`), where every feasible
      schedule projects to a feasible relaxation assignment (so only `INFEASIBLE` eliminates
      a profile; `OPEN` escalates to the exact full-horizon model).
- Certified conditional M5 two-way closer split (`get_certified_m05_two_way_split`), enforcing
  all strict hypotheses including explicit verification that `L = (15, 13)` has no job
  successor (`(15, 14) not in B_p`), falling back to unsplit solving whenever any hypothesis
  is unmet.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from functools import lru_cache
import time
from typing import Any

import numpy as np
from ortools.sat.python import cp_model as cp

OpKey = tuple[int, int]
SigKey = tuple[tuple[int, int], ...]
ProfKey = tuple[SigKey, int]


def sig_key(alts: dict[int, int]) -> SigKey:
    return tuple(sorted((int(m), int(d)) for m, d in alts.items()))


def canonical_profile_keys(typ: dict[OpKey, SigKey]) -> list[ProfKey]:
    group_counts = Counter(typ.values())
    return sorted((g, m) for g in group_counts for m, _ in g)


def validate_inputs_strict(
    job_lens: dict[int, int],
    A: dict[OpKey, dict[int, int]],
    typ: dict[OpKey, SigKey],
    p: dict[ProfKey, int],
    H: int,
) -> tuple[Counter[SigKey], defaultdict[int, Counter[int]]]:
    """Enforces strict input integrity contracts (never bypassed under `python3 -O`)."""
    if type(H) is not int or H < 1:
        raise ValueError(f"Horizon H must be a positive exact int, got {H!r}")
    for j, n in job_lens.items():
        if type(j) is not int or type(n) is not int or n < 1:
            raise ValueError(f"Invalid job length entry {(j, n)!r}")
    expected_ops = {(j, k) for j, n in job_lens.items() for k in range(n)}
    if set(A.keys()) != expected_ops or set(typ.keys()) != expected_ops:
        raise ValueError("Inconsistent operation sets across job_lens, A, and typ")
    for u, alts in A.items():
        if not alts:
            raise ValueError(f"Empty alternative set for operation {u}")
        for m, d in alts.items():
            if type(m) is not int or m < 0:
                raise ValueError(f"Invalid machine id {m!r} for operation {u}")
            if type(d) is not int or d <= 0:
                raise ValueError(f"Non-positive or non-int duration {d!r} for {(u, m)}")
        if dict(typ[u]) != alts:
            raise ValueError(f"Signature mismatch for operation {u}: {typ[u]} vs {alts}")

    group_counts = Counter(typ.values())
    profile_sums: Counter[SigKey] = Counter()
    machine_durs: defaultdict[int, Counter[int]] = defaultdict(Counter)
    for (g, m), n in p.items():
        if type(n) is not int or n < 0:
            raise ValueError(f"Invalid profile count for {(g, m)}: {n!r}")
        if n > 0:
            g_dict = dict(g)
            if m not in g_dict:
                raise ValueError(f"Ineligible machine {m} for signature {g}")
            profile_sums[g] += n
            machine_durs[m][g_dict[m]] += n
    if profile_sums != group_counts:
        raise ValueError(f"Profile group-sum mismatch: got {profile_sums}, expected {group_counts}")
    return group_counts, machine_durs


@lru_cache(maxsize=65536)
def exact_subset_slots(hist_items: tuple[tuple[int, int], ...], d: int) -> tuple[int, ...]:
    """Exact set of reachable start ticks for an operation of duration `d` on a machine
    whose multiset of operation durations and unit idle ticks is `hist_items`.
    """
    removed = False
    reachable = {0}
    for dur_val, cnt in hist_items:
        use_cnt = cnt
        if dur_val == d and not removed:
            use_cnt = cnt - 1
            removed = True
        for _ in range(use_cnt):
            reachable |= {t + dur_val for t in reachable}
    return tuple(sorted(reachable))


def run_domain_propagation(
    job_lens: dict[int, int],
    B_in: dict[OpKey, dict[int, int]],
    H: int,
    max_iters: int = 30,
    *,
    require_fixed_point: bool = False,
) -> tuple[bool, dict[OpKey, dict[int, int]], dict[OpKey, int], dict[OpKey, int]]:
    """Sound head/tail, unary-dedicated-load, and pairwise disjunctive propagation at horizon `H`.

    Every eliminated machine choice and tightened head/tail is a valid necessary condition.
    Set `require_fixed_point=True` to verify explicitly that convergence occurred within `max_iters`.
    """
    al = {u: dict(a) for u, a in B_in.items()}
    if any(not a for a in al.values()):
        return False, al, {}, {}
    rm: dict[OpKey, int] = {}
    qm: dict[OpKey, int] = {}
    for j, n_k in job_lens.items():
        acc = 0
        for k in range(n_k):
            rm[(j, k)] = acc
            acc += min(al[(j, k)].values())
        acc = 0
        for k in range(n_k - 1, -1, -1):
            qm[(j, k)] = acc
            acc += min(al[(j, k)].values())

    converged = False
    for _ in range(max_iters):
        changed = False
        for j, n_k in job_lens.items():
            for k in range(1, n_k):
                nv = rm[(j, k - 1)] + min(al[(j, k - 1)].values())
                if nv > rm[(j, k)]:
                    rm[(j, k)] = nv
                    changed = True
            for k in range(n_k - 2, -1, -1):
                nv = qm[(j, k + 1)] + min(al[(j, k + 1)].values())
                if nv > qm[(j, k)]:
                    qm[(j, k)] = nv
                    changed = True
        for u in list(al.keys()):
            dead = [m for m, pv in al[u].items() if rm[u] + pv + qm[u] > H]
            if dead:
                for m in dead:
                    del al[u][m]
                if not al[u]:
                    return False, al, rm, qm
                changed = True
        by_ded: defaultdict[int, list[OpKey]] = defaultdict(list)
        for u, a in al.items():
            if len(a) == 1:
                by_ded[next(iter(a))].append(u)
        for m, ops in by_ded.items():
            ded_sum = sum(al[u][m] for u in ops)
            min_r = min(rm[u] for u in ops)
            min_q = min(qm[u] for u in ops)
            if min_r + ded_sum + min_q > H:
                return False, al, rm, qm
            for u, a in al.items():
                if len(a) > 1 and m in a:
                    if min(rm[u], min_r) + ded_sum + a[m] + min(qm[u], min_q) > H:
                        del a[m]
                        if not a:
                            return False, al, rm, qm
                        changed = True
            for i1 in range(len(ops)):
                u = ops[i1]
                pu = al[u][m]
                for i2 in range(i1 + 1, len(ops)):
                    v = ops[i2]
                    pv = al[v][m]
                    uv_ok = rm[u] + pu + pv + qm[v] <= H
                    vu_ok = rm[v] + pv + pu + qm[u] <= H
                    if not uv_ok and not vu_ok:
                        return False, al, rm, qm
                    if not uv_ok:
                        if rm[v] + pv > rm[u]:
                            rm[u] = rm[v] + pv
                            changed = True
                        if qm[u] + pu > qm[v]:
                            qm[v] = qm[u] + pu
                            changed = True
                    elif not vu_ok:
                        if rm[u] + pu > rm[v]:
                            rm[v] = rm[u] + pu
                            changed = True
                        if qm[v] + pv > qm[u]:
                            qm[u] = qm[v] + pv
                            changed = True
        if not changed:
            converged = True
            break
    if require_fixed_point and not converged:
        raise RuntimeError(f"Domain propagation did not reach a fixed point within {max_iters} iterations")
    return True, al, rm, qm


def enumerate_profiles_compact_linear(
    A: dict[OpKey, dict[int, int]],
    r: dict[OpKey, int],
    q: dict[OpKey, int],
    *,
    H: int,
    extra_eq: dict[ProfKey, int] | None = None,
    extra_ub: dict[ProfKey, int] | None = None,
    presolve: bool = True,
    tl_s: float = 120.0,
) -> tuple[str, list[ProfKey], list[bytes], float]:
    """Exact Zero-Auxiliary Dominated Linear Profile Enumerator.

    Enforces `0 < t <= H` threshold inequalities expanded over flexible subsets with exact
    subset-dominance pruning (`sum_{g in D\\S} d_{g,m} * G[g] <= b - a`).
    Returns `(status_name, canonical_keys, sorted_profile_bytes, elapsed_s)`.
    """
    t0 = time.perf_counter()
    typ = {u: sig_key(a) for u, a in A.items()}
    group_counts = Counter(typ.values())
    by_g: defaultdict[SigKey, list[OpKey]] = defaultdict(list)
    for u, g in typ.items():
        by_g[g].append(u)
    keys = canonical_profile_keys(typ)
    m_to_g: defaultdict[int, list[tuple[SigKey, int]]] = defaultdict(list)
    for g, m in keys:
        m_to_g[m].append((g, dict(g)[m]))

    mdl = cp.CpModel()
    X: dict[ProfKey, Any] = {}
    for g, m in keys:
        ub = group_counts[g]
        if len(g) == 1:
            X[(g, m)] = mdl.new_constant(ub)
        else:
            X[(g, m)] = mdl.new_int_var(0, ub, "")
    for g, cnt in group_counts.items():
        if len(g) > 1:
            mdl.add(sum(X[(g, m)] for m, _ in g) == cnt)
    if extra_eq:
        for k_gm, val in extra_eq.items():
            mdl.add(X[k_gm] == int(val))
    if extra_ub:
        for k_gm, ub_v in extra_ub.items():
            mdl.add(X[k_gm] <= int(ub_v))

    for m, gs in sorted(m_to_g.items()):
        mdl.add(sum(d * X[(g, m)] for g, d in gs) <= H)
        for arr in (r, q):
            ts = sorted({arr[u] for g, _ in gs for u in by_g[g] if 0 < arr[u] <= H})
            for t in ts:
                cap = H - t
                flex_terms = []
                ded_load = 0
                for g, d in gs:
                    k_cnt = sum(1 for u in by_g[g] if arr[u] < t)
                    if k_cnt == group_counts[g]:
                        continue
                    if len(g) == 1:
                        ded_load += d * (group_counts[g] - k_cnt)
                    else:
                        flex_terms.append((g, d, k_cnt))
                rem = cap - ded_load
                if rem < 0:
                    return "INFEASIBLE", keys, [], time.perf_counter() - t0
                if not flex_terms:
                    continue
                n_f = len(flex_terms)
                rows = []
                for mask in range(1, 1 << n_f):
                    S_idx = [i for i in range(n_f) if (mask >> i) & 1]
                    rhs = rem + sum(flex_terms[i][1] * flex_terms[i][2] for i in S_idx)
                    if rhs < 0:
                        return "INFEASIBLE", keys, [], time.perf_counter() - t0
                    max_lhs = sum(flex_terms[i][1] * group_counts[flex_terms[i][0]] for i in S_idx)
                    if rhs >= max_lhs:
                        continue
                    rows.append((frozenset(S_idx), rhs))
                rows.sort(key=lambda x: (len(x[0]), x[1]))
                kept: list[tuple[frozenset[int], int]] = []
                for D_set, b in rows:
                    dom = False
                    for S_set, a in kept:
                        if S_set.issubset(D_set):
                            extra = sum(flex_terms[i][1] * group_counts[flex_terms[i][0]] for i in (D_set - S_set))
                            if extra <= b - a:
                                dom = True
                                break
                    if not dom:
                        kept.append((D_set, b))
                for S_set, a in kept:
                    mdl.add(sum(flex_terms[i][1] * X[(flex_terms[i][0], m)] for i in S_set) <= a)

    err = mdl.validate()
    if err:
        raise ValueError(f"Compact linear enumerator model invalid: {err}")

    class _Collector(cp.CpSolverSolutionCallback):
        def __init__(self) -> None:
            super().__init__()
            self.sols: list[bytes] = []

        def on_solution_callback(self) -> None:
            self.sols.append(bytes(self.value(X[k]) for k in keys))

    s = cp.CpSolver()
    par = s.parameters
    par.num_workers = 1
    par.enumerate_all_solutions = True
    par.keep_all_feasible_solutions_in_presolve = True
    par.max_time_in_seconds = float(tl_s)
    if presolve:
        par.linearization_level = 1
        par.cp_model_probing_level = 0
        par.cut_level = 0
    else:
        par.cp_model_presolve = False

    cb = _Collector()
    st = s.solve(mdl, cb)
    if st == cp.MODEL_INVALID:
        raise ValueError(f"CP-SAT MODEL_INVALID during profile enumeration: {s.response_stats()}")
    if st == cp.OPTIMAL and len(cb.sols) == 0:
        raise RuntimeError("Inconsistent CP-SAT enumeration: status OPTIMAL with 0 solutions collected")
    if st == cp.INFEASIBLE and len(cb.sols) != 0:
        raise RuntimeError(f"Inconsistent CP-SAT enumeration: status INFEASIBLE with {len(cb.sols)} solutions")
    return s.status_name(st), keys, sorted(set(cb.sols)), time.perf_counter() - t0


def joint_prefix_suffix_filter(
    A: dict[OpKey, dict[int, int]],
    r: dict[OpKey, int],
    q: dict[OpKey, int],
    typ: dict[OpKey, SigKey],
    keys: list[ProfKey],
    profs: list[bytes],
    *,
    H: int,
) -> list[bytes]:
    """Sound joint prefix/suffix contention filter across coupled signature groups."""
    if not profs:
        return []
    key_idx = {k: i for i, k in enumerate(keys)}
    group_counts = Counter(typ.values())
    by_g: defaultdict[SigKey, list[OpKey]] = defaultdict(list)
    for u, g in typ.items():
        by_g[g].append(u)
    m_to_g: defaultdict[int, list[tuple[SigKey, int]]] = defaultdict(list)
    for g, m in keys:
        m_to_g[m].append((g, dict(g)[m]))

    P = np.frombuffer(b"".join(profs), dtype=np.uint8).reshape(len(profs), len(keys)).astype(np.int32)
    alive = np.ones(len(profs), dtype=bool)

    for arr in (r, q):
        slacks: dict[tuple[int, int], np.ndarray] = {}
        c_gt: dict[tuple[SigKey, int], int] = {}
        for m, gs in m_to_g.items():
            ts = sorted({arr[u] for g, _ in gs for u in by_g[g] if 0 < arr[u] <= H})
            for t in ts:
                req = np.zeros(len(profs), dtype=np.int32)
                for g, d in gs:
                    cg = c_gt.get((g, t))
                    if cg is None:
                        cg = sum(1 for u in by_g[g] if arr[u] < t)
                        c_gt[(g, t)] = cg
                    req += d * np.maximum(0, P[:, key_idx[(g, m)]] - cg)
                s_mt = (H - t) - req
                alive &= (s_mt >= 0)
                slacks[(m, t)] = s_mt

        for g, cnt in group_counts.items():
            if len(g) <= 1:
                continue
            ms_g = [m for m, _ in g]
            g_dict = dict(g)
            by_m_ts: dict[int, list[tuple[int, int]]] = {}
            for m in ms_g:
                m_ts = sorted({t for (mm, t) in slacks if mm == m})
                lst = []
                for t in m_ts:
                    cg = c_gt.get((g, t))
                    if cg is None:
                        cg = sum(1 for u in by_g[g] if arr[u] < t)
                        c_gt[(g, t)] = cg
                    if 0 < cg < cnt:
                        lst.append((cg, t))
                by_m_ts[m] = lst

            ks = sorted({cg for lst in by_m_ts.values() for cg, _ in lst})
            if not ks:
                continue
            cur_max = {m: np.zeros(len(profs), dtype=np.int32) for m in ms_g}
            ptrs = {m: 0 for m in ms_g}
            for k in ks:
                tot_need = np.zeros(len(profs), dtype=np.int32)
                for m in ms_g:
                    lst = by_m_ts[m]
                    d_gm = g_dict[m]
                    p_col = P[:, key_idx[(g, m)]]
                    while ptrs[m] < len(lst) and lst[ptrs[m]][0] <= k:
                        cg, t = lst[ptrs[m]]
                        s_mt = slacks[(m, t)]
                        need_t = np.maximum(0, np.minimum(p_col, cg) - np.floor_divide(np.maximum(0, s_mt), d_gm))
                        cur_max[m] = np.maximum(cur_max[m], need_t)
                        ptrs[m] += 1
                    tot_need += cur_max[m]
                alive &= (tot_need <= k)

    return [profs[i] for i in np.flatnonzero(alive)]


def profile_induced_head_tail_filter(
    job_lens: dict[int, int],
    A: dict[OpKey, dict[int, int]],
    typ: dict[OpKey, SigKey],
    keys: list[ProfKey],
    profs: list[bytes],
    *,
    H: int,
) -> list[bytes]:
    """Sound profile-conditioned head/tail machine-span filter."""
    if not profs:
        return []
    out: list[bytes] = []
    for pb in profs:
        p = dict(zip(keys, pb, strict=True))
        dmin_u: dict[OpKey, int] = {}
        ok = True
        for u, a in A.items():
            ds = [d for m, d in a.items() if p.get((typ[u], m), 0) > 0]
            if not ds:
                ok = False
                break
            dmin_u[u] = min(ds)
        if not ok:
            continue
        rp: dict[OpKey, int] = {}
        qp: dict[OpKey, int] = {}
        for j, n_k in job_lens.items():
            acc = 0
            for k in range(n_k):
                rp[(j, k)] = acc
                acc += dmin_u[(j, k)]
            if acc > H:
                ok = False
                break
            acc = 0
            for k in range(n_k - 1, -1, -1):
                qp[(j, k)] = acc
                acc += dmin_u[(j, k)]
        if not ok:
            continue
        loads: Counter[int] = Counter()
        for (g, m), cnt in p.items():
            if cnt > 0:
                loads[m] += dict(g)[m] * cnt
        for m, ld in loads.items():
            ops_m = [u for u, a in A.items() if m in a and p.get((typ[u], m), 0) > 0]
            if not ops_m or min(rp[u] for u in ops_m) + ld + min(qp[u] for u in ops_m) > H:
                ok = False
                break
        if ok:
            out.append(pb)
    return out


def profile_unary_interval_prefilter(
    job_lens: dict[int, int],
    A: dict[OpKey, dict[int, int]],
    typ: dict[OpKey, SigKey],
    keys: list[ProfKey],
    pb: bytes,
    *,
    H: int,
    tl_s: float = 0.5,
) -> bool:
    """Profile-conditioned unary energetic 0-1 routing prefilter.

    Returns False ONLY on proven necessary infeasibility:
      (1) empty profile-reduced operation domain,
      (2) infeasibility detected by `run_domain_propagation`,
      (3) fewer surviving eligible operations than required profile multiplicity `p[(g, m)]`, or
      (4) CP-SAT proving `INFEASIBLE` on the energetic 0-1 routing relaxation.
    Any non-INFEASIBLE CP-SAT outcome (including timeout) conservatively keeps the profile.
    """
    p = dict(zip(keys, pb, strict=True))
    B = {u: {m: d for m, d in a.items() if p.get((typ[u], m), 0) > 0} for u, a in A.items()}
    if any(not b for b in B.values()):
        return False
    ok, B_p, r, q = run_domain_propagation(job_lens, B, H=H)
    if not ok:
        return False
    av = Counter((typ[u], m) for u, b in B_p.items() for m in b)
    if any(need > 0 and av[k] < need for k, need in p.items()):
        return False

    c = cp.CpModel()
    yv: dict[tuple[OpKey, int], Any] = {}
    Y: defaultdict[ProfKey, list[Any]] = defaultdict(list)
    by_m: defaultdict[int, list[OpKey]] = defaultdict(list)
    for u, b in sorted(B_p.items()):
        if len(b) == 1:
            m = next(iter(b))
            v = c.new_constant(1)
            yv[(u, m)] = v
            Y[(typ[u], m)].append(v)
            by_m[m].append(u)
        else:
            ys = []
            for m in sorted(b):
                v = c.new_bool_var("")
                ys.append(v)
                yv[(u, m)] = v
                Y[(typ[u], m)].append(v)
                by_m[m].append(u)
            c.add_exactly_one(ys)

    for k_gm, need in p.items():
        if need > 0:
            c.add(sum(Y[k_gm]) == need)
    for j, n_k in job_lens.items():
        c.add(sum(B_p[(j, k)][m] * yv[((j, k), m)] for k in range(n_k) for m in B_p[(j, k)]) <= H)
    for m, us in sorted(by_m.items()):
        c.add(sum(B_p[u][m] * yv[(u, m)] for u in us) <= H)
        us_q = sorted(us, key=lambda u: -q[u])
        for a_t in sorted({r[u] for u in us_q}):
            terms = []
            tot = 0
            for i_u, u in enumerate(us_q):
                if r[u] >= a_t:
                    terms.append(B_p[u][m] * yv[(u, m)])
                    tot += B_p[u][m]
                if i_u + 1 < len(us_q) and q[us_q[i_u + 1]] == q[u]:
                    continue
                cap = max(0, H - a_t - q[u])
                if tot > cap:
                    c.add(sum(terms) <= cap)

    s = cp.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = float(tl_s)
    st = s.solve(c)
    if st == cp.MODEL_INVALID:
        raise ValueError(f"CP-SAT MODEL_INVALID in unary interval prefilter: {s.response_stats()}")
    return st != cp.INFEASIBLE


def normalize_schedule_bidirectional(ops: list[dict[str, Any]], H: int) -> dict[OpKey, tuple[int, int]]:
    """Constructive bidirectional schedule normalizer (`t <= H//2` left-shift, `t > H//2` right-shift).

    Preserves routing, job/machine orders, profile counts, and makespan `<= H`.
    Callers MUST validate `ops` strictly BEFORE calling this function.
    """
    M = H // 2
    by_u = {
        (o["job_id"], o["op_index"]): (o["machine_id"], o["start"], o["end"] - o["start"])
        for o in ops
    }
    by_m: defaultdict[int, list[tuple[int, OpKey]]] = defaultdict(list)
    for u, (m, st, _) in by_u.items():
        by_m[m].append((st, u))
    mach_pred: dict[OpKey, OpKey] = {}
    mach_succ: dict[OpKey, OpKey] = {}
    for _, lst in by_m.items():
        lst.sort()
        for idx, (_, u) in enumerate(lst):
            if idx > 0:
                mach_pred[u] = lst[idx - 1][1]
            if idx + 1 < len(lst):
                mach_succ[u] = lst[idx + 1][1]

    early = {u for u, (_, st, _) in by_u.items() if st <= M}
    late = {u for u, (_, st, _) in by_u.items() if st > M}
    new_st: dict[OpKey, int] = {}

    for u in sorted(early, key=lambda uu: (by_u[uu][1], uu[1])):
        j, k = u
        lb = 0
        if (j, k - 1) in early:
            lb = max(lb, new_st[(j, k - 1)] + by_u[(j, k - 1)][2])
        if u in mach_pred and mach_pred[u] in early:
            mp = mach_pred[u]
            lb = max(lb, new_st[mp] + by_u[mp][2])
        new_st[u] = lb

    for u in sorted(late, key=lambda uu: (by_u[uu][1] + by_u[uu][2], uu[1]), reverse=True):
        j, k = u
        ub = H
        if (j, k + 1) in late:
            ub = min(ub, new_st[(j, k + 1)])
        if u in mach_succ and mach_succ[u] in late:
            ub = min(ub, new_st[mach_succ[u]])
        new_st[u] = ub - by_u[u][2]

    return {u: (by_u[u][0], new_st[u]) for u in by_u}


def build_boolean_flow_model(
    job_lens: dict[int, int],
    A: dict[OpKey, dict[int, int]],
    typ: dict[OpKey, SigKey],
    p: dict[ProfKey, int],
    *,
    H: int,
    W: int,
    use_bidirectional_norm: bool = False,
    fast_backward: bool = False,
    witness: dict[OpKey, tuple[int, int]] | None = None,
) -> tuple[
    str | None,
    cp.CpModel | None,
    dict[tuple[OpKey, int, int], Any] | None,
    list[tuple[OpKey, int, int, int, Any]],
    dict[OpKey, dict[int, int]] | None,
    dict[OpKey, int] | None,
]:
    """Builds the pure-Boolean machine time-flow model for a fixed routing profile.

    - When `2 * W > H` (full horizon, e.g. `W = 96` at `H = 191`, `W = 97` at `H = 192`),
      the model is exact and may optionally enable bidirectional idle-support normalization
      (`use_bidirectional_norm=True`).
    - When `2 * W <= H` (short-window relaxation, e.g. `W = 62` at `H = 191`), flow balances
      at interior ticks `W <= x <= H - W` are relaxed and fully internal starts `T` collapse to
      one Boolean variable with optimistic predecessor end `min(T) + d` and optimistic successor
      start `max(T)`. Every feasible schedule projects to a feasible relaxation assignment, so
      `INFEASIBLE` soundly refutes the profile, whereas `FEASIBLE` does NOT imply a valid schedule.
    """
    _, machine_durs = validate_inputs_strict(job_lens, A, typ, p, H)
    if type(W) is not int or not (1 <= W <= H // 2 + 1):
        raise ValueError(f"Window W={W} out of valid range [1, {H // 2 + 1}] for H={H}")
    is_exact = 2 * W > H
    if use_bidirectional_norm and not is_exact:
        raise ValueError(f"Bidirectional normalization requires full horizon (2*W > H); got W={W}, H={H}")

    B: dict[OpKey, dict[int, int]] = {}
    for u, o in A.items():
        bu = {m: d for m, d in o.items() if p.get((typ[u], m), 0) > 0}
        if not bu:
            return "INFEASIBLE", None, None, [], None, None
        B[u] = bu
    ok, B_p, r, q = run_domain_propagation(job_lens, B, H=H)
    if not ok:
        return "INFEASIBLE", None, None, [], None, None
    av = Counter((typ[u], m) for u, b in B_p.items() for m in b)
    for k_gm, need in p.items():
        if need > 0 and av[k_gm] < need:
            return "INFEASIBLE", None, None, [], None, None

    S: dict[int, int] = {}
    for m, d_hist in machine_durs.items():
        sm = H - sum(dur_val * cnt for dur_val, cnt in d_hist.items())
        if sm < 0:
            return "INFEASIBLE", None, None, [], None, None
        S[m] = sm
        ops_m = [u for u, b in B_p.items() if m in b]
        if not ops_m or min(r[u] for u in ops_m) + min(q[u] for u in ops_m) > sm:
            return "INFEASIBLE", None, None, [], None, None

    c = cp.CpModel()
    bit = lambda: c.new_bool_var("")
    Y: defaultdict[ProfKey, list[Any]] = defaultdict(list)
    I: defaultdict[tuple[int, int], list[Any]] = defaultdict(list)
    O: defaultdict[tuple[int, int], list[Any]] = defaultdict(list)
    V: defaultdict[OpKey, list[tuple[int, int, Any]]] = defaultdict(list)
    X_lit: dict[tuple[OpKey, int, int], Any] = {}
    gap_lit: dict[tuple[int, int], Any] = {}
    exact_vars: list[tuple[OpKey, int, int, int, Any]] = []

    for u, b in sorted(B_p.items()):
        ys = []
        wit_ok = 0
        for m, dur in sorted(b.items()):
            v = bit()
            ys.append(v)
            Y[(typ[u], m)].append(v)
            if witness is not None:
                c.add(v == int(witness[u][0] == m))
            hist = machine_durs[m].copy()
            if S[m] > 0:
                hist[1] = hist.get(1, 0) + S[m]
            ed = []
            mid = []
            for a_t in exact_subset_slots(tuple(sorted(hist.items())), dur):
                if not (r[u] <= a_t <= H - q[u] - dur):
                    continue
                if W <= a_t and a_t + dur <= H - W:
                    mid.append(a_t)
                    continue
                lit = bit()
                ed.append(lit)
                if witness is not None and witness[u] == (m, a_t):
                    c.add(lit == 1)
                    wit_ok += 1
                X_lit[(u, m, a_t)] = lit
                V[u].append((a_t, a_t + dur, lit))
                O[(m, a_t)].append(lit)
                I[(m, a_t + dur)].append(lit)
                if is_exact:
                    exact_vars.append((u, m, a_t, a_t + dur, lit))
            if mid:
                if is_exact:
                    raise RuntimeError("Invariant broken: non-empty interior bucket when 2*W > H")
                lit = bit()
                ed.append(lit)
                if witness is not None and witness[u][0] == m and witness[u][1] in mid:
                    c.add(lit == 1)
                    wit_ok += 1
                # Optimistic bounds for projection soundness: E'_u = min(mid)+dur <= E_u <= S_v <= max(mid) = S'_v
                V[u].append((max(mid), min(mid) + dur, lit))
            c.add_exactly_one([~v, *ed])
        if witness is not None and wit_ok != 1:
            raise ValueError(f"Fail-closed witness pinning failed on {u}: matched={wit_ok} target={witness[u]}")
        c.add_exactly_one(ys)

    for k_gm, n in p.items():
        if n > 0:
            c.add(sum(Y[k_gm]) == n)

    for m in sorted(machine_durs):
        gaps = []
        for x in range(H):
            if W <= x < H - W or S[m] == 0:
                continue
            lit = bit()
            gaps.append(lit)
            gap_lit[(m, x)] = lit
            O[(m, x)].append(lit)
            I[(m, x + 1)].append(lit)
        if gaps:
            c.add(sum(gaps) <= S[m])
        c.add_exactly_one(O[(m, 0)])
        c.add_exactly_one(I[(m, H)])
        for x in range(1, H):
            if W <= x <= H - W:
                continue
            off = bit()
            c.add_exactly_one([off, *I[(m, x)]])
            c.add_exactly_one([off, *O[(m, x)]])

    if use_bidirectional_norm:
        M = H // 2
        starts: defaultdict[tuple[OpKey, int], list[Any]] = defaultdict(list)
        ends: defaultdict[tuple[OpKey, int], list[Any]] = defaultdict(list)
        for (u, m, t), a_lit in X_lit.items():
            starts[(u, t)].append(a_lit)
            ends[(u, t + B_p[u][m])].append(a_lit)
        for ((j, k), m, t), a_lit in X_lit.items():
            e = t + B_p[(j, k)][m]
            if t <= M:
                z = gap_lit.get((m, t - 1)) if t > 0 else None
                support = ends[((j, k - 1), t)]
            else:
                z = gap_lit.get((m, e)) if e < H else None
                support = starts[((j, k + 1), e)]
            if z is not None:
                c.add_bool_or([~a_lit, ~z, *support])

    for (j, k), vs in sorted(V.items()):
        if k == 0:
            continue
        L_end: defaultdict[int, list[Any]] = defaultdict(list)
        R_start: defaultdict[int, list[Any]] = defaultdict(list)
        for _a_t, e_t, lit in V[(j, k - 1)]:
            L_end[e_t].append(lit)
        for a_t, _e_t, lit in vs:
            R_start[a_t].append(lit)
        if fast_backward:
            nxt = None
            for x in sorted(L_end.keys() | R_start.keys(), reverse=True):
                if x in R_start:
                    z = list(R_start[x])
                    if nxt is not None:
                        z.append(nxt)
                    if len(z) == 1:
                        nxt = z[0]
                    else:
                        nxt = bit()
                        c.add_exactly_one([~nxt, *z])
                for lit in L_end.get(x, ()):
                    if nxt is None:
                        c.add(lit == 0)
                    else:
                        c.add_implication(lit, nxt)
        prev = None
        for x in sorted(L_end.keys() | R_start.keys()):
            if x in L_end:
                z = list(L_end[x])
                if prev is not None:
                    z.append(prev)
                if len(z) == 1:
                    prev = z[0]
                else:
                    prev = bit()
                    c.add_exactly_one([~prev, *z])
            for lit in R_start.get(x, ()):
                if prev is None:
                    c.add(lit == 0)
                else:
                    c.add_implication(lit, prev)

    err = c.validate()
    if err:
        raise ValueError(f"CP-SAT model invalid before solve: {err}")
    return None, c, X_lit, exact_vars, B_p, q


def get_certified_m05_two_way_split(
    X_lit: dict[tuple[OpKey, int, int], Any],
    B_p: dict[OpKey, dict[int, int]],
    q: dict[OpKey, int],
    p: dict[ProfKey, int],
    H: int,
) -> list[tuple[OpKey, Any]] | None:
    """Certified conditional M5 (s_5 in {0, 1}) two-way closer split under full bidirectional normalization.

    Verifies every hypothesis of the M5 Closer Lemma, including explicitly that `L = (15, 13)`
    has NO job successor (`(15, 14) not in B_p`), before returning the exhaustive candidate arcs
    at `t = 175`. Returns `None` whenever ANY hypothesis fails so the caller proceeds unsplit.
    """
    s = H - sum(dict(g)[m] * v for (g, m), v in p.items() if m == 5)
    ops = [u for u, b in B_p.items() if 5 in b]
    tail = lambda r_lim: {u for u in ops if q[u] <= r_lim}
    L = (15, 13)
    U = [(8, 9), (14, 10)]
    if not (
        H == 191
        and s in (0, 1)
        and tail(s) == {L}
        and L in B_p
        and 5 in B_p[L]
        and B_p[L][5] == 11
        and (L[0], L[1] + 1) not in B_p
        and all((L[0], kk) in B_p for kk in range(L[1]))
        and tail(s + 11) == {L, *U}
        and sum(v for (g, m), v in p.items() if m == 5) >= 2
    ):
        return None
    for j, k in U:
        v = (j, k + 1)
        if (
            (j, k) not in B_p
            or 5 not in B_p[(j, k)]
            or B_p[(j, k)][5] != 5
            or v not in B_p
            or (j, k + 2) in B_p
        ):
            return None
        for m, d in B_p[v].items():
            if m == 5 or d > 11:
                return None
            if any(b[m] + q[w] <= 11 + s - d for w, b in B_p.items() if w != v and m in b):
                return None
    return [(u, X_lit[(u, 5, 175)]) for u in U if (u, 5, 175) in X_lit]


def solve_boolean_flow_profile_detailed(
    job_lens: dict[int, int],
    A: dict[OpKey, dict[int, int]],
    typ: dict[OpKey, SigKey],
    p: dict[ProfKey, int],
    *,
    H: int,
    W: int,
    tl_s: float = 12.0,
    seed: int = 2020000,
    use_bidirectional_norm: bool = False,
    fast_backward: bool = False,
    use_m05_split: bool = False,
    witness: dict[OpKey, tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Fail-closed solver entrypoint returning full execution telemetry."""
    t0 = time.perf_counter()
    if witness is not None and use_m05_split:
        raise ValueError("Cannot enable M5 split in witness-pinning mode")
    if use_m05_split and not use_bidirectional_norm:
        raise ValueError("Certified M5 split strictly requires full bidirectional normalization (use_bidirectional_norm=True)")

    early, c, X_lit, exact_vars, B_p, q = build_boolean_flow_model(
        job_lens,
        A,
        typ,
        p,
        H=H,
        W=W,
        use_bidirectional_norm=use_bidirectional_norm,
        fast_backward=fast_backward,
        witness=witness,
    )
    solver_params = {
        "H": H,
        "W": W,
        "tl_s": float(tl_s),
        "seed": int(seed),
        "use_bidirectional_norm": bool(use_bidirectional_norm),
        "fast_backward": bool(fast_backward),
        "use_m05_split": bool(use_m05_split),
        "num_workers": 1,
        "cp_model_presolve": False,
        "linearization_level": 0,
        "cp_model_probing_level": 0,
        "symmetry_level": 0,
        "max_presolve_iterations": 1,
        "use_sat_inprocessing": not bool(fast_backward),
    }
    if early == "INFEASIBLE":
        return {
            "status": "INFEASIBLE",
            "wall_s": time.perf_counter() - t0,
            "conflicts": 0,
            "schedule": None,
            "early_pruned": True,
            "solver_invoked": False,
            "m05_split_applied": False,
            "solver_params": solver_params,
        }
    if c is None or X_lit is None or B_p is None or q is None:
        raise RuntimeError("Internal invariant broken: missing CP-SAT model after non-early build")
    is_exact = 2 * W > H

    def _run_cp(mod: cp.CpModel, sd: int) -> tuple[int, int, cp.CpSolver]:
        s = cp.CpSolver()
        par = s.parameters
        par.num_workers = 1
        par.max_time_in_seconds = float(tl_s)
        par.random_seed = int(sd)
        par.linearization_level = 0
        par.cp_model_probing_level = 0
        par.symmetry_level = 0
        par.max_presolve_iterations = 1
        par.cp_model_presolve = False
        if fast_backward:
            par.use_sat_inprocessing = False
        st_l = s.solve(mod)
        if st_l == cp.MODEL_INVALID:
            raise ValueError(f"CP-SAT MODEL_INVALID: {s.response_stats()}")
        return st_l, int(s.num_conflicts), s

    if use_m05_split:
        branches = get_certified_m05_two_way_split(X_lit, B_p, q, p, H)
        if branches is not None:
            if not branches:
                return {
                    "status": "INFEASIBLE",
                    "wall_s": time.perf_counter() - t0,
                    "conflicts": 0,
                    "schedule": None,
                    "early_pruned": True,
                    "solver_invoked": False,
                    "m05_split_applied": True,
                    "solver_params": solver_params,
                }
            tot_cf = 0
            for bi, (_, lit) in enumerate(branches):
                b_mod = c.clone()
                b_mod.add_bool_or([lit])
                st, cf, slv = _run_cp(b_mod, seed + bi * 101)
                tot_cf += cf
                if st in (cp.OPTIMAL, cp.FEASIBLE):
                    ops = [
                        {"job_id": u[0], "op_index": u[1], "machine_id": m, "start": a_t, "end": e_t}
                        for u, m, a_t, e_t, l_var in exact_vars
                        if slv.value(l_var)
                    ]
                    return {
                        "status": "FEASIBLE",
                        "wall_s": time.perf_counter() - t0,
                        "conflicts": tot_cf,
                        "schedule": {"makespan": max((o["end"] for o in ops), default=0), "operations": ops},
                        "early_pruned": False,
                        "solver_invoked": True,
                        "m05_split_applied": True,
                        "solver_params": solver_params,
                    }
                if st != cp.INFEASIBLE:
                    return {
                        "status": "UNKNOWN",
                        "wall_s": time.perf_counter() - t0,
                        "conflicts": tot_cf,
                        "schedule": None,
                        "early_pruned": False,
                        "solver_invoked": True,
                        "m05_split_applied": True,
                        "solver_params": solver_params,
                    }
            return {
                "status": "INFEASIBLE",
                "wall_s": time.perf_counter() - t0,
                "conflicts": tot_cf,
                "schedule": None,
                "early_pruned": False,
                "solver_invoked": True,
                "m05_split_applied": True,
                "solver_params": solver_params,
            }

    st, cf, slv = _run_cp(c, seed)
    dt = time.perf_counter() - t0
    if st == cp.INFEASIBLE:
        return {
            "status": "INFEASIBLE",
            "wall_s": dt,
            "conflicts": cf,
            "schedule": None,
            "early_pruned": False,
            "solver_invoked": True,
            "m05_split_applied": False,
            "solver_params": solver_params,
        }
    if st in (cp.OPTIMAL, cp.FEASIBLE):
        if is_exact:
            ops = [
                {"job_id": u[0], "op_index": u[1], "machine_id": m, "start": a_t, "end": e_t}
                for u, m, a_t, e_t, l_var in exact_vars
                if slv.value(l_var)
            ]
            return {
                "status": "FEASIBLE",
                "wall_s": dt,
                "conflicts": cf,
                "schedule": {"makespan": max((o["end"] for o in ops), default=0), "operations": ops},
                "early_pruned": False,
                "solver_invoked": True,
                "m05_split_applied": False,
                "solver_params": solver_params,
            }
        # Short-window relaxation: a positive outcome does NOT prove a valid schedule exists.
        return {
            "status": "FEASIBLE" if witness is not None else "OPEN",
            "wall_s": dt,
            "conflicts": cf,
            "schedule": None,
            "early_pruned": False,
            "solver_invoked": True,
            "m05_split_applied": False,
            "solver_params": solver_params,
        }
    return {
        "status": "UNKNOWN",
        "wall_s": dt,
        "conflicts": cf,
        "schedule": None,
        "early_pruned": False,
        "solver_invoked": True,
        "m05_split_applied": False,
        "solver_params": solver_params,
    }


def solve_boolean_flow_profile(
    job_lens: dict[int, int],
    A: dict[OpKey, dict[int, int]],
    typ: dict[OpKey, SigKey],
    p: dict[ProfKey, int],
    *,
    H: int,
    W: int,
    tl_s: float = 12.0,
    seed: int = 2020000,
    use_bidirectional_norm: bool = False,
    fast_backward: bool = False,
    use_m05_split: bool = False,
    witness: dict[OpKey, tuple[int, int]] | None = None,
) -> tuple[str, float, int, dict[str, Any] | None]:
    """Tuple-returning wrapper around `solve_boolean_flow_profile_detailed`."""
    res = solve_boolean_flow_profile_detailed(
        job_lens,
        A,
        typ,
        p,
        H=H,
        W=W,
        tl_s=tl_s,
        seed=seed,
        use_bidirectional_norm=use_bidirectional_norm,
        fast_backward=fast_backward,
        use_m05_split=use_m05_split,
        witness=witness,
    )
    return res["status"], res["wall_s"], res["conflicts"], res["schedule"]
