#!/usr/bin/env python3
# Copyright (c) 2026 Marek Thomas van der Hoeven (operating as tightbound.ai).
# Licensed under Part B of LICENSE (Non-Commercial Academic Research & Verification License;
# source-available, not an OSI open-source license). See ../LICENSE for full terms.
"""Self-contained clean-room verifier for Brandimarte mk10 lower bound Cmax >= 192 (H = 191 INFEASIBLE).

Starts directly from raw `../data/mk10.txt` (SHA-256 verified) and uses only `prover_h191.py`,
`verify_hard2_trees.py`, `../schedule/verify_ub192_standalone.py`, NumPy, and Google OR-Tools CP-SAT.

Available CLI modes:
  --mode self-test  : Verifies raw `data/mk10.txt` SHA-256, validates the raw `OPT = 192` JSON
                      schedule BEFORE normalization, separately validates the bidirectionally
                      normalized schedule, confirms acceptance at `H = 192` under both the
                      short-window relaxation (`W = 62`) and exact normalized model (`W = 97`),
                      and verifies refutation at `H = 191` on BOTH the `OPT = 192` routing profile
                      (early load bound) and a surviving `mk10` profile with all loads <= 191
                      (confirming CP-SAT is genuinely invoked and proves `INFEASIBLE`).
  --mode verify-all : Full from-scratch clean-room verification starting from raw `data/mk10.txt`:
                      Step 1 (`n12 <= 8`, 525 classes, `cp_model_presolve=False`, requiring exact
                      status `INFEASIBLE` with 0 solutions), Step 2 (`n12 in {9,10}`, 25 classes,
                      144 -> 59 -> 59/59 INFEASIBLE), Step 3 (all 10 classes `n12 in {11,12,13}`,
                      42,317 -> 22,120 -> 17,552 -> 13,597 canonical survivors, SHA-256 verified),
                      independent disjointness & hard-2 structural partition audit, Step 4A
                      (13,595 direct profiles), and Step 4B (442 exact tree leaves for `#2559`
                      and `#144`), logging per-profile and per-leaf execution records.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import concurrent.futures
from datetime import datetime, timezone
import hashlib
import importlib.metadata as importlib_md
import json
import os
from pathlib import Path
import platform
import sys
import time
from typing import Any
import uuid

HERE = Path(__file__).resolve().parent
PUB_ROOT = HERE.parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(PUB_ROOT / "schedule"))

import numpy as np
import ortools
import prover_h191 as p191
import verify_hard2_trees as vh2
import verify_ub192_standalone as ub_val

MK10_PATH = PUB_ROOT / "data/mk10.txt"
OPT192_SCHED_PATH = PUB_ROOT / "schedule/mk10_opt192_schedule.json"
MANIFEST_PATH = HERE / "mk10_lb192_hard2_tree_manifest.json"

EXPECTED_MK10_SHA = "9602d49ab54bb8167723c364fcf88e81dfaaa602a01e823b166b3bc749092c9b"
EXPECTED_CANON_SURVIVORS_SHA = "31ed08cd2eb5309cfc4f656cb9c2861c4cc10546a32ef24c2033a6b8e61b6d23"
EXPECTED_COUNTS = {"raw": 42317, "prefix": 22120, "ht": 17552, "interval": 13597}
HORIZON = 191

# A canonical mk10 H=191 surviving profile whose machine loads are all <= 191 (used in self-test to verify solver invocation).
SELF_TEST_SOLVER_INVOKED_H191_HEX = (
    "090000000a000007000006010100010b00000b000c000000000602000808050b0002000a00000903010000020005000003090000070005020000060908000000050100000b06050900000d"
)

ALL_10_CLASSES: list[tuple[int, int, int, int]] = [
    (11, 0, 0, 2),
    (11, 0, 1, 1),
    (11, 0, 2, 0),
    (11, 1, 0, 1),
    (11, 1, 1, 0),
    (11, 2, 0, 0),
    (12, 0, 0, 1),
    (12, 0, 1, 0),
    (12, 1, 0, 0),
    (13, 0, 0, 0),
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"[CLEANROOM FAIL] {msg}")


def get_environment_metadata() -> dict[str, Any]:
    """Records exact Python, NumPy, and OR-Tools distribution metadata and module versions."""
    def _dist_ver(pkg: str) -> str:
        try:
            return importlib_md.version(pkg)
        except importlib_md.PackageNotFoundError:
            return "unknown"

    return {
        "python_version": sys.version.replace("\n", " "),
        "platform": platform.platform(),
        "machine": platform.machine(),
        "numpy_module_version": getattr(np, "__version__", "unknown"),
        "numpy_dist_version": _dist_ver("numpy"),
        "ortools_module_version": getattr(ortools, "__version__", "unknown"),
        "ortools_dist_version": _dist_ver("ortools"),
    }


def load_raw_mk10() -> tuple[str, dict[int, int], dict[tuple[int, int], dict[int, int]]]:
    return ub_val.parse_mk10_raw(MK10_PATH.read_bytes())


def validate_normalized_schedule(
    jl: dict[int, int],
    A: dict[tuple[int, int], dict[int, int]],
    sched: dict[tuple[int, int], tuple[int, int]],
    expected_mk: int,
) -> None:
    """Validates a normalized `{op: (machine, start)}` map independently after normalization."""
    require(set(sched.keys()) == set(A.keys()), "Normalized operation set mismatch")
    by_m: defaultdict[int, list[tuple[int, int]]] = defaultdict(list)
    max_end = 0
    for u, (m, st) in sched.items():
        require(type(m) is int and type(st) is int and m in A[u] and st >= 0, f"Invalid normalized assignment {u}: {(m, st)}")
        en = st + A[u][m]
        by_m[m].append((st, en))
        if en > max_end:
            max_end = en
    for j, nk in jl.items():
        for k in range(nk - 1):
            m1, s1 = sched[(j, k)]
            _m2, s2 = sched[(j, k + 1)]
            require(s1 + A[(j, k)][m1] <= s2, f"Normalized precedence violation on job {j} op {k}")
    for m, ivs in by_m.items():
        ivs.sort()
        for i in range(len(ivs) - 1):
            require(ivs[i][1] <= ivs[i + 1][0], f"Normalized overlap on machine M{m}")
    require(max_end == expected_mk, f"Normalized makespan mismatch: expected {expected_mk}, got {max_end}")


def validate_witness_payload_and_run_gates(
    payload: Any,
    jl: dict[int, int],
    A: dict[tuple[int, int], dict[int, int]],
    mk10_sha: str,
) -> dict[str, Any]:
    """Validates raw schedule BEFORE normalization, then validates normalized schedule & runs H=192/H=191 gates."""
    # 1. Strictly validate raw list BEFORE any dict conversion or normalization!
    raw_summary = ub_val.validate_raw_schedule_dict(
        payload, jl, A, expected_makespan=192, expected_mk10_sha=mk10_sha
    )
    ops = payload["operations"]

    # 2. Constructively normalize and separately validate normalized witness.
    norm_wit = p191.normalize_schedule_bidirectional(ops, H=192)
    validate_normalized_schedule(jl, A, norm_wit, expected_mk=192)

    ok192, A192, _, _ = p191.run_domain_propagation(jl, A, H=192, require_fixed_point=True)
    require(ok192, "Domain propagation failed at H=192")
    t192 = {u: p191.sig_key(a) for u, a in A192.items()}
    keys192 = p191.canonical_profile_keys(t192)
    p192 = {k: 0 for k in keys192}
    for u, (m, _st) in norm_wit.items():
        p192[(t192[u], m)] += 1

    # 3. Verify pinned H=192 witness under short-window relaxation (W=62) and exact full-horizon model (W=97, 2*97>192).
    for W, bnorm, fast in [(62, False, True), (97, True, False)]:
        res = p191.solve_boolean_flow_profile_detailed(
            jl, A192, t192, p192, H=192, W=W, tl_s=10.0,
            use_bidirectional_norm=bnorm, fast_backward=fast, witness=norm_wit,
        )
        require(
            res["status"] == "FEASIBLE" and res["solver_invoked"],
            f"Soundness gate FAILED at H=192 (W={W}, norm={bnorm}): {res}",
        )

    # 4a. Confirm OPT=192 routing profile is refuted at H=191 (early load bound on M2 = 192 > 191).
    ok191, A191, _, _ = p191.run_domain_propagation(jl, A, H=191, require_fixed_point=True)
    require(ok191, "Domain propagation failed at H=191")
    t191 = {u: p191.sig_key(a) for u, a in A191.items()}
    keys191 = p191.canonical_profile_keys(t191)
    p191_opt = {k: 0 for k in keys191}
    for u, (m, _st) in norm_wit.items():
        p191_opt[(t191[u], m)] += 1
    res_early = p191.solve_boolean_flow_profile_detailed(
        jl, A191, t191, p191_opt, H=191, W=62, tl_s=5.0, use_bidirectional_norm=False, fast_backward=True
    )
    require(res_early["status"] == "INFEASIBLE", f"Expected H=191 INFEASIBLE on OPT=192 profile, got {res_early}")

    # 4b. Confirm an H=191 profile with ALL machine loads <= 191 genuinely builds CP-SAT & invokes solver -> INFEASIBLE.
    p_surv = dict(zip(keys191, bytes.fromhex(SELF_TEST_SOLVER_INVOKED_H191_HEX), strict=True))
    surv_loads = {m: sum(dict(g)[m] * v for (g, m2), v in p_surv.items() if m2 == m) for m in range(15)}
    require(max(surv_loads.values()) <= 191, f"Self-test surviving profile exceeds H=191 load: {surv_loads}")
    res_solver = p191.solve_boolean_flow_profile_detailed(
        jl, A191, t191, p_surv, H=191, W=62, tl_s=10.0, use_bidirectional_norm=False, fast_backward=True
    )
    require(
        res_solver["status"] == "INFEASIBLE" and res_solver["solver_invoked"] and not res_solver["early_pruned"],
        f"Expected solver-invoked H=191 INFEASIBLE on surviving profile, got {res_solver}",
    )

    return {
        "raw_summary": raw_summary,
        "early_h191_pruned": res_early["early_pruned"],
        "solver_invoked_h191_conflicts": res_solver["conflicts"],
        "solver_invoked_h191_wall_s": round(res_solver["wall_s"], 3),
    }


def run_self_test() -> dict[str, Any]:
    print("=== [SELF-TEST] Raw mk10 SHA-256 + Pre-Normalization Witness Validation + H=192/H=191 Solver Gates ===", flush=True)
    sha, jl, A = load_raw_mk10()
    payload = ub_val.loads_unique_json(OPT192_SCHED_PATH.read_bytes())
    out = validate_witness_payload_and_run_gates(payload, jl, A, sha)
    print(
        f"  [PASS] mk10 SHA-256 verified ({sha[:12]}...), raw UB=192 schedule validated BEFORE normalization, "
        f"normalized witness accepted at H=192 (W=62 relaxation & W=97 exact), OPT=192 profile rejected at H=191, "
        f"and solver-invoked H=191 surviving profile proved INFEASIBLE ({out['solver_invoked_h191_conflicts']} conflicts, "
        f"{out['solver_invoked_h191_wall_s']}s).",
        flush=True,
    )
    return out


def _interval_prefilter_worker(args: tuple[Any, ...]) -> list[bytes]:
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    jl, A, typ, keys, pb_batch, H = args
    return [pb for pb in pb_batch if p191.profile_unary_interval_prefilter(jl, A, typ, keys, pb, H=H, tl_s=0.5)]


def _enum_class_worker(args: tuple[Any, ...]) -> tuple[tuple[int, int, int, int], int, int, list[bytes], float]:
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    tup, jl, A191, r191, q191, typ, keys, g12 = args
    n12, n04, n02, n00 = tup
    eq = {(g12, 12): n12, (g12, 4): n04, (g12, 2): n02, (g12, 0): n00}
    st_c, kc, p_raw, dt_e = p191.enumerate_profiles_compact_linear(
        A191, r191, q191, H=HORIZON, extra_eq=eq, presolve=True, tl_s=3600.0
    )
    require(kc == keys, f"Key mismatch for class {tup}")
    if st_c == "INFEASIBLE":
        require(len(p_raw) == 0, f"Class {tup} returned INFEASIBLE with non-empty profiles")
    elif st_c == "OPTIMAL":
        require(len(p_raw) > 0, f"Class {tup} returned OPTIMAL with 0 profiles")
    else:
        raise ValueError(f"Enumeration did not reach a decisive status for class {tup}: {st_c}")
    s1 = p191.joint_prefix_suffix_filter(A191, r191, q191, typ, keys, p_raw, H=HORIZON)
    s2 = p191.profile_induced_head_tail_filter(jl, A191, typ, keys, s1, H=HORIZON)
    return tup, len(p_raw), len(s1), s2, dt_e


def _refute_direct_profile(args: tuple[Any, ...]) -> dict[str, Any]:
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    ckey, hx, jl, A, typ, keys, G, g12 = args
    pb = bytes.fromhex(hx)
    require(len(pb) == len(keys), f"Truncated hex {hx}")
    p = dict(zip(keys, pb, strict=True))
    for g, cnt in G.items():
        require(sum(p[(g, m)] for m, _ in g) == cnt, f"Group sum mismatch {hx[:16]}")
    if ckey != "n12_in_9_10":
        require(str(tuple(p[(g12, m)] for m in (12, 4, 2, 0))) == ckey, f"Class mismatch {ckey}")

    base_seed = 8800000 + (int(hx[:6], 16) % 1000000)
    stages = [
        ("RELAX_W62_fast", 62, 2.5, False, True, False),
        ("EXACT_W96_NORM_25s", 96, 25.0, True, False, False),
        ("EXACT_W96_NORM_M5SPLIT_1800s", 96, 1800.0, True, False, True),
        ("EXACT_W96_NORM_UNSPLIT_1800s", 96, 1800.0, True, False, False),
    ]
    attempts: list[dict[str, Any]] = []
    tot_dt = 0.0
    tot_cf = 0
    for si, (tag, W, tl, bnorm, fast, m05) in enumerate(stages):
        res = p191.solve_boolean_flow_profile_detailed(
            jl, A, typ, p, H=HORIZON, W=W, tl_s=tl, seed=base_seed + si * 7919,
            use_bidirectional_norm=bnorm, fast_backward=fast, use_m05_split=m05,
        )
        tot_dt += res["wall_s"]
        tot_cf += res["conflicts"]
        deciding_label = tag
        if m05 and not res["m05_split_applied"]:
            deciding_label = "EXACT_W96_NORM_FALLBACK_UNSPLIT_1800s"
        attempts.append({
            "stage": tag,
            "effective_stage": deciding_label,
            "status": res["status"],
            "wall_s": round(res["wall_s"], 3),
            "conflicts": res["conflicts"],
            "early_pruned": res["early_pruned"],
            "solver_invoked": res["solver_invoked"],
            "m05_split_applied": res["m05_split_applied"],
            "solver_params": res["solver_params"],
        })
        if res["status"] == "INFEASIBLE":
            return {
                "horizon": HORIZON,
                "ckey": ckey,
                "hex": hx,
                "status": "INFEASIBLE",
                "deciding_stage": deciding_label,
                "m05_split_applied": bool(res["m05_split_applied"]),
                "wall_s": round(tot_dt, 3),
                "conflicts": tot_cf,
                "attempts": attempts,
                "schedule": None,
            }
        if res["status"] == "FEASIBLE":
            return {
                "horizon": HORIZON,
                "ckey": ckey,
                "hex": hx,
                "status": "FEASIBLE",
                "deciding_stage": deciding_label,
                "m05_split_applied": bool(res["m05_split_applied"]),
                "wall_s": round(tot_dt, 3),
                "conflicts": tot_cf,
                "attempts": attempts,
                "schedule": res["schedule"],
            }
    return {
        "horizon": HORIZON,
        "ckey": ckey,
        "hex": hx,
        "status": "UNKNOWN",
        "deciding_stage": None,
        "m05_split_applied": False,
        "wall_s": round(tot_dt, 3),
        "conflicts": tot_cf,
        "attempts": attempts,
        "schedule": None,
    }


def check_empty_enumeration_result(status: str, profiles: list[bytes]) -> None:
    """Enforces decisive INFEASIBLE status on empty enumeration (rejects OPTIMAL-with-0, UNKNOWN, MODEL_INVALID)."""
    require(
        status == "INFEASIBLE" and len(profiles) == 0,
        f"Empty enumeration requires status='INFEASIBLE' and 0 profiles; got status={status!r}, n={len(profiles)}",
    )


def run_steps_0_to_3(workers: int) -> dict[str, Any]:
    t0 = time.perf_counter()
    sha, jl, raw = load_raw_mk10()
    ok, A191, r191, q191 = p191.run_domain_propagation(jl, raw, H=HORIZON, require_fixed_point=True)
    require(ok, "Domain propagation failed at H=191")
    typ = {u: p191.sig_key(a) for u, a in A191.items()}
    G = Counter(typ.values())
    keys = p191.canonical_profile_keys(typ)
    m12_sigs = [g for g in G if 12 in dict(g)]
    require(len(m12_sigs) == 1, f"Expected 1 unique M12 signature, got {len(m12_sigs)}")
    g12 = m12_sigs[0]
    require(g12 == ((0, 12), (2, 8), (4, 5), (12, 11)) and G[g12] == 13, f"Unexpected M12 signature: {g12}")
    print(
        f"=== [STEP 0: RAW MK10 + PROPAGATION @ H=191] ops={len(A191)} sigs={len(G)} vars={len(keys)} M12=13 -> 560 classes ===",
        flush=True,
    )

    st8, _, p8, dt8 = p191.enumerate_profiles_compact_linear(
        A191, r191, q191, H=HORIZON, extra_ub={(g12, 12): 8}, presolve=False, tl_s=300.0
    )
    check_empty_enumeration_result(st8, p8)
    print(f"  [PASS STEP 1] n12 <= 8 (525 classes, presolve=False): INFEASIBLE ({dt8:.3f}s)", flush=True)

    t_s2_start = time.perf_counter()
    st10, k10, p10, _dt10 = p191.enumerate_profiles_compact_linear(
        A191, r191, q191, H=HORIZON, extra_ub={(g12, 12): 10}, presolve=False, tl_s=600.0
    )
    require(st10 == "OPTIMAL" and k10 == keys and len(p10) == 144, f"n12 in {{9,10}} enum failed: {st10}, n={len(p10)}")
    s10_1 = p191.joint_prefix_suffix_filter(A191, r191, q191, typ, keys, p10, H=HORIZON)
    s10_2 = p191.profile_induced_head_tail_filter(jl, A191, typ, keys, s10_1, H=HORIZON)
    s10_3 = [pb.hex() for pb in s10_2 if p191.profile_unary_interval_prefilter(jl, A191, typ, keys, pb, H=HORIZON, tl_s=1.0)]
    require(len(s10_3) == 59, f"Expected 59 n12 in {{9,10}} survivors, got {len(s10_3)}")
    step2_enum_filter_wall_s = round(time.perf_counter() - t_s2_start, 3)
    t_n10 = time.perf_counter()
    n10_jobs = [("n12_in_9_10", hx, jl, A191, typ, keys, G, g12) for hx in s10_3]
    n10_records: list[dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for rec in ex.map(_refute_direct_profile, n10_jobs, chunksize=1):
            if rec["status"] == "FEASIBLE":
                ub_val.validate_raw_schedule_dict(rec["schedule"], jl, raw, expected_makespan=None, expected_mk10_sha=None)
            require(rec["status"] == "INFEASIBLE", f"n12 in {{9,10}} profile NOT refuted: {rec['hex']} -> {rec['status']}")
            n10_records.append(rec)
    step2_refutation_wall_s = round(time.perf_counter() - t_n10, 3)
    step2_wall_s = round(time.perf_counter() - t_s2_start, 3)
    print(
        f"  [PASS STEP 2] n12 in {{9,10}} (25 classes, presolve=False): 144 -> 59 -> 59/59 INFEASIBLE "
        f"(enum+filter={step2_enum_filter_wall_s:.2f}s, refutation={step2_refutation_wall_s:.2f}s, total={step2_wall_s:.2f}s)",
        flush=True,
    )

    print(f"=== [STEP 3: FRESH PARALLEL ENUMERATION + FILTERS ON ALL 10 CLASSES (workers={min(workers, 10)})] ===", flush=True)
    enum_jobs = [(tup, jl, A191, r191, q191, typ, keys, g12) for tup in ALL_10_CLASSES]
    enum_results = {}
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(ALL_10_CLASSES))) as ex:
        for tup, n_raw, n_pref, s2, dt_e in ex.map(_enum_class_worker, enum_jobs):
            enum_results[tup] = (n_raw, n_pref, s2, dt_e)

    cls_summary = {}
    all_survivors: dict[str, list[str]] = {}
    tot_raw = tot_pref = tot_ht = tot_iv = 0
    for tup in ALL_10_CLASSES:
        ckey = str(tup)
        n_raw, n_pref, s2, dt_e = enum_results[tup]
        if s2:
            bsz = max(1, (len(s2) + workers * 4 - 1) // (workers * 4))
            batches = [(jl, A191, typ, keys, s2[i : i + bsz], HORIZON) for i in range(0, len(s2), bsz)]
            s3_bytes = []
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
                for out_b in ex.map(_interval_prefilter_worker, batches):
                    s3_bytes.extend(out_b)
            s3_hex = sorted(pb.hex() for pb in s3_bytes)
        else:
            s3_hex = []
        tot_raw += n_raw
        tot_pref += n_pref
        tot_ht += len(s2)
        tot_iv += len(s3_hex)
        cls_summary[ckey] = {
            "raw": n_raw,
            "after_prefix": n_pref,
            "after_ht": len(s2),
            "after_interval_prefilter": len(s3_hex),
            "enum_s": round(dt_e, 2),
        }
        all_survivors[ckey] = s3_hex
        print(
            f"  {ckey:14s}: raw={n_raw:6,} -> prefix={n_pref:6,} -> HT={len(s2):6,} -> interval={len(s3_hex):5,} ({dt_e:5.1f}s)",
            flush=True,
        )

    canonical_all_hex = sorted(hx for lst in all_survivors.values() for hx in lst)
    require(len(canonical_all_hex) == len(set(canonical_all_hex)) == tot_iv, "Duplicate survivor hex!")
    canon_sha = hashlib.sha256("\n".join(canonical_all_hex).encode("ascii")).hexdigest()
    require(
        tot_raw == EXPECTED_COUNTS["raw"]
        and tot_pref == EXPECTED_COUNTS["prefix"]
        and tot_ht == EXPECTED_COUNTS["ht"]
        and tot_iv == EXPECTED_COUNTS["interval"],
        f"Canonical count mismatch: {(tot_raw, tot_pref, tot_ht, tot_iv)}",
    )
    require(canon_sha == EXPECTED_CANON_SURVIVORS_SHA, f"Canonical survivor SHA-256 mismatch: {canon_sha}")
    print(
        f"  [PASS STEP 3] TOTAL: raw={tot_raw:,} -> prefix={tot_pref:,} -> HT={tot_ht:,} -> interval={tot_iv:,} | "
        f"canon_sha={canon_sha[:16]}... ({time.perf_counter()-t0:.1f}s)",
        flush=True,
    )
    return {
        "mk10_sha256": sha,
        "jl": jl,
        "raw": raw,
        "A191": A191,
        "typ": typ,
        "G": G,
        "g12": g12,
        "keys": keys,
        "step1_wall_s": round(dt8, 3),
        "step2_enum_filter_wall_s": step2_enum_filter_wall_s,
        "step2_refutation_wall_s": step2_refutation_wall_s,
        "step2_wall_s": step2_wall_s,
        "step2_records": n10_records,
        "cls_summary": cls_summary,
        "all_survivors": all_survivors,
        "canonical_survivors_sha256": canon_sha,
        "tot_raw": tot_raw,
        "tot_prefix": tot_pref,
        "tot_ht": tot_ht,
        "tot_interval": tot_iv,
    }


def verify_disjoint_coverage(all_survivors: dict[str, list[str]]) -> tuple[list[tuple[str, str]], list[tuple[str, str]]]:
    """Verifies that direct (13,595) and hard-2 tree (2) profiles are disjoint, cover all 13,597 survivors, and match documented canonical indices."""
    hard2_expected = {vh2.HX_2559: "(12, 1, 0, 0)", vh2.HX_144: "(12, 1, 0, 0)"}
    all_pairs = [(ck, hx) for ck, lst in sorted(all_survivors.items()) for hx in lst]
    all_hex_set = {hx for _, hx in all_pairs}
    require(len(all_pairs) == len(all_hex_set) == 13597, f"Expected 13,597 unique survivors, got {len(all_hex_set)}")

    sorted_global_hex = sorted(all_hex_set)
    sorted_cls_hex = sorted(all_survivors["(12, 1, 0, 0)"])
    require(sorted_global_hex.index(vh2.HX_144) == 5726, "Profile #144 global 0-based index mismatch")
    require(sorted_global_hex.index(vh2.HX_2559) == 5727, "Profile #2559 global 0-based index mismatch")
    require(sorted_cls_hex.index(vh2.HX_144) == 2549, "Profile #144 class 0-based index mismatch")
    require(sorted_cls_hex.index(vh2.HX_2559) == 2550, "Profile #2559 class 0-based index mismatch")

    tree_pairs = [(ck, hx) for ck, hx in all_pairs if hx in hard2_expected]
    direct_pairs = [(ck, hx) for ck, hx in all_pairs if hx not in hard2_expected]
    require(len(tree_pairs) == 2, f"Expected 2 tree profiles in survivor set, found {len(tree_pairs)}")
    for ck, hx in tree_pairs:
        require(ck == hard2_expected[hx], f"Tree profile {hx[:16]} belongs to unexpected class {ck}")
    require(len(direct_pairs) == 13595, f"Expected 13,595 direct profiles, found {len(direct_pairs)}")
    require(
        {hx for _, hx in direct_pairs}.isdisjoint({hx for _, hx in tree_pairs})
        and ({hx for _, hx in direct_pairs} | {hx for _, hx in tree_pairs}) == all_hex_set,
        "Direct + tree profile partition is not disjoint/exhaustive",
    )
    return direct_pairs, tree_pairs


def _load_strict_resumed_direct(
    direct_jsonl: Path,
    direct_class_by_hex: dict[str, str],
    expected_mk10_sha: str,
    expected_manifest_sha: str,
    expected_code_hashes: dict[str, str],
) -> dict[str, dict[str, Any]]:
    """Loads trusted local resume JSONL strictly: rejects duplicate JSON keys, truncated lines, FEASIBLE records, and hash/identity mismatches."""
    resumed: dict[str, dict[str, Any]] = {}
    for line_no, line in enumerate(direct_jsonl.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        try:
            rec = ub_val.loads_unique_json(line.encode("utf-8"))
        except json.JSONDecodeError as exc:
            raise ValueError(f"[CLEANROOM FAIL] Resume direct line {line_no}: malformed/truncated JSONL ({exc})") from exc
        require(isinstance(rec, dict), f"Resume direct line {line_no}: record must be a JSON object")
        st = rec.get("status")
        hx = rec.get("hex")
        require(st != "FEASIBLE", f"Resume direct line {line_no}: contradictory/counterexample FEASIBLE record on {hx!r}")
        if st != "INFEASIBLE":
            continue
        require(hx in direct_class_by_hex, f"Resume direct line {line_no}: unknown profile hex {hx!r}")
        require(rec.get("ckey") == direct_class_by_hex[hx], f"Resume direct line {line_no}: class mismatch on {hx}")
        require(rec.get("horizon") == HORIZON, f"Resume direct line {line_no}: horizon mismatch")
        require(rec.get("mk10_sha256") == expected_mk10_sha, f"Resume direct line {line_no}: mk10_sha256 mismatch")
        require(rec.get("manifest_sha256") == expected_manifest_sha, f"Resume direct line {line_no}: manifest_sha256 mismatch")
        require(rec.get("code_sha256") == expected_code_hashes, f"Resume direct line {line_no}: code_sha256 mismatch (stale verifier code)")
        resumed[hx] = rec
    return resumed


def main() -> None:
    ap = argparse.ArgumentParser(description="Clean-room verifier for Brandimarte mk10 LB = 192 (H = 191 INFEASIBLE).")
    ap.add_argument("--mode", choices=["self-test", "verify-all"], required=True)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out-dir", type=Path, default=None, help="Optional directory for per-profile/per-leaf JSONL logs & summary JSON.")
    ap.add_argument("--resume", action="store_true", help="Resume from existing trusted local JSONL logs in --out-dir (requires --out-dir).")
    ap.add_argument("--overwrite", action="store_true", help="Allow overwriting existing logs/report in --out-dir when --resume is not set.")
    args = ap.parse_args()

    if args.resume:
        require(args.out_dir is not None, "--resume requires --out-dir")

    t_start = time.perf_counter()
    started_at_utc = datetime.now(timezone.utc).isoformat()
    run_id = f"mk10-h191-{uuid.uuid4().hex[:12]}"
    code_hashes = vh2.get_code_hashes()
    env_meta = get_environment_metadata()
    self_test_out = run_self_test()
    if args.mode == "self-test":
        print("VERIFIED SELF-TEST OK", flush=True)
        return

    if args.out_dir is not None and not args.resume and not args.overwrite:
        for fname in (
            "step2_profiles_59.jsonl",
            "direct_profiles_13595.jsonl",
            "hard2_2559_leaves_151.jsonl",
            "hard2_144_leaves_291.jsonl",
            "mk10_lb192_verification_report.json",
        ):
            target_f = args.out_dir / fname
            require(
                not target_f.exists(),
                f"Refusing to overwrite existing output file {target_f} without --resume or --overwrite.",
            )

    # Always run independent hard-2 structural partition, manifest, and canonical-leaf audit BEFORE live solving.
    print("=== [PRE-SOLVE STRUCTURAL AUDIT: HARD-2 PARTITIONS, MANIFEST & CANONICAL 442 LEAVES] ===", flush=True)
    hard2_audit = vh2.audit_partition_and_manifest(MANIFEST_PATH)
    print(
        f"  [PASS STRUCTURAL AUDIT] #2559 ({hard2_audit['profiles']['2559']['unique_structural_leaves']} leaves) & "
        f"#144 ({hard2_audit['profiles']['144']['unique_structural_leaves']} leaves) + canonical 442-leaf inventory verified independently.",
        flush=True,
    )

    s03 = run_steps_0_to_3(args.workers)
    jl, raw, A191, typ, G, g12, keys = s03["jl"], s03["raw"], s03["A191"], s03["typ"], s03["G"], s03["g12"], s03["keys"]
    direct_pairs, _tree_pairs = verify_disjoint_coverage(s03["all_survivors"])
    direct_class_by_hex = {hx: ck for ck, hx in direct_pairs}
    print("  [PASS COVERAGE PARTITION] 13,595 direct + 2 tree profiles (both in (12, 1, 0, 0), indices 5726/5727) = 13,597 disjoint union.", flush=True)

    direct_jsonl: Path | None = None
    if args.out_dir is not None:
        args.out_dir.mkdir(parents=True, exist_ok=True)
        step2_jsonl = args.out_dir / "step2_profiles_59.jsonl"
        with step2_jsonl.open("w", encoding="utf-8") as s2f:
            for rec in s03["step2_records"]:
                stamped = dict(rec)
                stamped["run_id"] = run_id
                stamped["mk10_sha256"] = s03["mk10_sha256"]
                stamped["manifest_sha256"] = hard2_audit["manifest_sha256"]
                stamped["code_sha256"] = code_hashes
                stamped["recorded_at_utc"] = datetime.now(timezone.utc).isoformat()
                s2f.write(json.dumps(stamped) + "\n")
        direct_jsonl = args.out_dir / "direct_profiles_13595.jsonl"

    resumed_direct: dict[str, dict[str, Any]] = {}
    if args.resume and direct_jsonl is not None and direct_jsonl.exists():
        resumed_direct = _load_strict_resumed_direct(
            direct_jsonl,
            direct_class_by_hex,
            s03["mk10_sha256"],
            hard2_audit["manifest_sha256"],
            code_hashes,
        )

    pending_direct = [(ck, hx) for ck, hx in direct_pairs if hx not in resumed_direct]
    print(
        f"=== [STEP 4A: DIRECT REFUTATION OF {len(direct_pairs):,} SURVIVORS "
        f"(resumed INFEASIBLE={len(resumed_direct):,}, pending={len(pending_direct):,}, workers={args.workers}, run_id={run_id}) ===",
        flush=True,
    )
    jobs = [(ck, hx, jl, A191, typ, keys, G, g12) for ck, hx in pending_direct]
    meths: Counter[str] = Counter(r["deciding_stage"] for r in resumed_direct.values())
    closed_direct: dict[str, dict[str, Any]] = dict(resumed_direct)
    undecided_direct: list[str] = []
    feasible_direct: list[dict[str, Any]] = []
    t4 = time.perf_counter()

    out_f = None
    if direct_jsonl is not None:
        mode = "a" if args.resume and direct_jsonl.exists() else "w"
        out_f = direct_jsonl.open(mode, encoding="utf-8")
    try:
        if jobs:
            with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
                for done_i, rec in enumerate(ex.map(_refute_direct_profile, jobs, chunksize=4), 1):
                    rec["run_id"] = run_id
                    rec["mk10_sha256"] = s03["mk10_sha256"]
                    rec["manifest_sha256"] = hard2_audit["manifest_sha256"]
                    rec["code_sha256"] = code_hashes
                    rec["recorded_at_utc"] = datetime.now(timezone.utc).isoformat()
                    if out_f is not None:
                        out_f.write(json.dumps(rec) + "\n")
                        out_f.flush()
                    if rec["status"] == "INFEASIBLE":
                        closed_direct[rec["hex"]] = rec
                        meths[rec["deciding_stage"]] += 1
                    elif rec["status"] == "FEASIBLE":
                        feasible_direct.append(rec)
                        ub_val.validate_raw_schedule_dict(rec["schedule"], jl, raw, expected_makespan=None, expected_mk10_sha=None)
                        print(f"  [CRITICAL COUNTEREXAMPLE] VALID H=191 SCHEDULE FOUND ON {rec['ckey']} {rec['hex']}!", flush=True)
                    else:
                        undecided_direct.append(rec["hex"])
                        print(f"  [OPEN/UNDECIDED] {rec['ckey']} {rec['hex'][:16]}...: {rec['status']} ({rec['wall_s']}s)", flush=True)
                    if done_i % 500 == 0 or done_i == len(jobs):
                        print(
                            f"  [{done_i:5d}/{len(jobs):,} new | {len(closed_direct):,}/{len(direct_pairs):,} INFEASIBLE] "
                            f"wall={time.perf_counter()-t4:.1f}s stages={dict(meths)}",
                            flush=True,
                        )
    finally:
        if out_f is not None:
            out_f.close()

    require(not feasible_direct, f"Counterexample FEASIBLE schedule(s) found at H=191: {[r['hex'] for r in feasible_direct]}")
    require(
        len(closed_direct) == len(direct_pairs) and not undecided_direct,
        f"Direct refutation incomplete: {len(closed_direct)}/{len(direct_pairs)} INFEASIBLE, undecided={len(undecided_direct)}",
    )

    m5_req = sum(1 for r in closed_direct.values() for a in r["attempts"] if a["solver_params"]["use_m05_split"])
    m5_app = sum(1 for r in closed_direct.values() for a in r["attempts"] if a["m05_split_applied"])
    m5_stats = {
        "m5_split_requested": m5_req,
        "m5_split_applied": m5_app,
        "m5_unsplit_fallback": m5_req - m5_app,
    }

    print("=== [STEP 4B: LIVE TREE REFUTATION OF FINAL 2 PROFILES (#2559: 151 leaves & #144: 291 leaves)] ===", flush=True)
    hard2_live = {}
    for tag, n_exp in (("2559", 151), ("144", 291)):
        tag_jsonl = (args.out_dir / f"hard2_{tag}_leaves_{n_exp}.jsonl") if args.out_dir is not None else None
        hard2_live[tag] = vh2.verify_profile_live(
            tag,
            workers=args.workers,
            dry_run=False,
            manifest_path=MANIFEST_PATH,
            out_jsonl=tag_jsonl,
            resume_jsonl=tag_jsonl if args.resume else None,
            run_id=run_id,
            overwrite=args.overwrite,
        )

    total_wall = round(time.perf_counter() - t_start, 2)
    finished_at_utc = datetime.now(timezone.utc).isoformat()
    canon_leaves_sha = hard2_audit["canonical_leaves_sha256"]
    cli_args_clean: list[str] = ["proof_lb192/verify_lb192.py"]
    skip_next = False
    for tok in sys.argv[1:]:
        if skip_next:
            cli_args_clean.append(Path(tok).name)
            skip_next = False
        elif tok == "--out-dir":
            cli_args_clean.append(tok)
            skip_next = True
        elif tok.startswith("--out-dir="):
            cli_args_clean.append("--out-dir=" + Path(tok.split("=", 1)[1]).name)
        else:
            cli_args_clean.append(tok)
    summary = {
        "claim": "Brandimarte mk10 Cmax >= 192 (H = 191 INFEASIBLE)",
        "verdict": "VERIFIED_COMPLETE",
        "run_id": run_id,
        "started_at_utc": started_at_utc,
        "finished_at_utc": finished_at_utc,
        "workers": args.workers,
        "command": " ".join(cli_args_clean),
        "resumed_direct_records": len(resumed_direct),
        "resumed_leaf_records": sum(int(v.get("resumed", 0)) for v in hard2_live.values()),
        "trusted_solver_note": (
            "The lower-bound proof trusts: (1) Google OR-Tools CP-SAT for Step 1 emptiness (n12 <= 8), "
            "complete profile enumeration in Step 2 (144 profiles) and Step 3 (42,317 profiles with "
            "keep_all_feasible_solutions_in_presolve=True), and all INFEASIBLE determinations; and "
            "(2) the deterministic/energetic Python prefilters and time-flow model builders in proof_lb192/*.py. "
            "No externally checked DRAT/LRAT proof certificates are emitted (FJSPLib certificate='no')."
        ),
        "environment": env_meta,
        "code_sha256": code_hashes,
        "mk10_sha256": s03["mk10_sha256"],
        "canonical_survivors_sha256": s03["canonical_survivors_sha256"],
        "hard2_manifest_sha256": hard2_audit["manifest_sha256"],
        "hard2_canonical_leaves_442_sha256": canon_leaves_sha,
        "self_test": self_test_out,
        "step1_n12_le_8": {"classes": 525, "status": "INFEASIBLE", "wall_s": s03["step1_wall_s"]},
        "step2_n12_9_10": {
            "classes": 25,
            "raw": 144,
            "survivors": 59,
            "closed_infeasible": len(s03["step2_records"]),
            "enum_filter_wall_s": s03["step2_enum_filter_wall_s"],
            "refutation_wall_s": s03["step2_refutation_wall_s"],
            "wall_s": s03["step2_wall_s"],
        },
        "step3_n12_11_13": {
            "classes": 10,
            "raw": s03["tot_raw"],
            "after_prefix": s03["tot_prefix"],
            "after_ht": s03["tot_ht"],
            "after_interval_prefilter": s03["tot_interval"],
            "per_class": s03["cls_summary"],
        },
        "step4a_direct": {
            "total": len(direct_pairs),
            "closed_infeasible": len(closed_direct),
            "undecided": len(undecided_direct),
            "feasible": len(feasible_direct),
            "deciding_stages": dict(meths),
            "m5_split_stats": m5_stats,
            "total_conflicts": sum(int(r["conflicts"]) for r in closed_direct.values()),
        },
        "step4b_hard2_trees": hard2_live,
        "step3_n12_ge_11_profiles_closed": len(closed_direct) + 2,
        "total_surviving_profiles_closed_all_n12": len(s03["step2_records"]) + len(closed_direct) + 2,
        "total_wall_s": total_wall,
    }
    if args.out_dir is not None:
        rep_path = args.out_dir / "mk10_lb192_verification_report.json"
        rep_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"WRITTEN REPORT -> {rep_path}", flush=True)
    print(
        f"VERIFIED: Brandimarte mk10 Cmax >= 192 (13,597/13,597 profiles & 442/442 tree leaves INFEASIBLE in {total_wall}s)!",
        flush=True,
    )


if __name__ == "__main__":
    main()
