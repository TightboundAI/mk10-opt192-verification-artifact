#!/usr/bin/env python3
# Copyright (c) 2026 Marek Thomas van der Hoeven (operating as tightbound.ai).
# Licensed under Part B of LICENSE (Non-Commercial Academic Research & Verification License;
# source-available, not an OSI open-source license). See ../LICENSE for full terms.
"""Self-contained structural auditor and live leaf verifier for the two tree-split profiles
(`#2559` and `#144`) of Brandimarte mk10 at H = 191.

Design:
- Starts directly from raw `../data/mk10.txt` (SHA-256 verified) and `mk10_lb192_hard2_tree_manifest.json`.
- Runs a completely independent set-based partition auditor (`audit_partition_and_manifest`) BEFORE
  any solver call (and in `--dry-run`):
    * Reconstructs admissible arcs directly from raw `mk10.txt` + profile bytes without invoking
      `prover_h191`'s propagation, subset-slot, or M5 helper.
    * Independently verifies every M5 split hypothesis (including `|J_15| == 14`, i.e. no successor of `(15,13)`).
    * Independently verifies inherited opposite-side boundary arcs at every interior tick `0 < t < H`,
      unit idle arcs on M5 (`(5,174)` and `(5,169)`), and exact routing multiplicity `p[(g, 8)] == 1`.
    * Compares exact per-parent sets of child decisions (rejecting duplicates, missing children,
      swapped pins, invalid arcs, duplicate JSON keys, or manifest count mismatches).
- `--dry-run` certifies ONLY structural partition coverage (never claiming solver UNSAT proof).
- Live execution solves every leaf via OR-Tools CP-SAT, writes per-leaf JSONL records stamped with
  `run_id`, `mk10_sha256`, `manifest_sha256`, `code_sha256`, full canonical pins, parameters, seed,
  time limit, wall time, conflicts, and status. Resume mode (`--resume-jsonl`) strictly verifies
  every resumed record's code/instance/manifest hashes and exact canonical pin set before reusing it.
- When `--profile both` is combined with `--out-jsonl foo.jsonl`, distinct per-profile output files
  (`foo_2559.jsonl` and `foo_144.jsonl`) are written automatically so the second profile never
  overwrites the first.

Usage:
  python3 -IB verify_hard2_trees.py --dry-run
  python3 -IB verify_hard2_trees.py --profile both --workers 12 --out-jsonl hard2_leaves.jsonl
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import concurrent.futures
from datetime import datetime, timezone
from functools import lru_cache
import hashlib
import itertools
import json
import os
from pathlib import Path
import sys
import time
from typing import Any
import uuid

HERE = Path(__file__).resolve().parent
PUB_ROOT = HERE.parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(PUB_ROOT / "schedule"))

from ortools.sat.python import cp_model as cp
import prover_h191 as p191
import verify_ub192_standalone as ub_val

MK10_PATH = PUB_ROOT / "data/mk10.txt"
DEFAULT_MANIFEST = HERE / "mk10_lb192_hard2_tree_manifest.json"
DEFAULT_CANONICAL_LEAVES = HERE / "hard2_canonical_leaves_442.json"
EXPECTED_MK10_SHA256 = "9602d49ab54bb8167723c364fcf88e81dfaaa602a01e823b166b3bc749092c9b"
HORIZON = 191

M12_SIG = ((0, 12), (2, 8), (4, 5), (12, 11))
G89 = ((8, 10), (9, 5))
G28 = ((0, 19), (1, 16), (2, 8), (8, 13), (9, 19))

HX_2559 = "070000020a000205000006010000010c00000b000c000000000701000808050b0002000a00020703010001020004000004080000070004030000040b08000000050100000b06050900000d"
HX_144 = "070000020a000205000006010000010c00000b000c000000000701000808050b0002000a00020703010001020004000003090000070004030000060908000000050100000b06050900010c"

_COMMON_LEVEL_QUESTIONS = ["M5", "I5.175", "O4.0 I4.191", "O1.0 I1.191 I6.191"]
INDEPENDENT_LEVEL_QUESTIONS: dict[int, list[str]] = {
    2559: _COMMON_LEVEL_QUESTIONS + ["O6.0 I5.170", "I4.180", "I6.176", "I1.180"],
    144: _COMMON_LEVEL_QUESTIONS + [
        "O6.0 O9.0",
        "I9.191 I5.170",
        "I4.180",
        "I6.176",
        "I1.180",
        "I4.170",
        "O4.5 I9.184",
        "I4.155",
        "O9.5",
        "I1.175",
        "R89",
        "R28",
    ],
}


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"[HARD2 AUDIT FAIL] {msg}")


def get_code_hashes() -> dict[str, str]:
    """Returns SHA-256 hashes of all three source-available LB verification scripts."""
    return {
        name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
        for name in ("prover_h191.py", "verify_lb192.py", "verify_hard2_trees.py")
    }


def _canonical_leaf_pins_json(task: tuple[Any, ...]) -> dict[str, Any]:
    """Extracts the canonical JSON-serializable pin identity of a leaf task."""
    _label, hx, arc_pins, gap_pins, route_pins = task[0], task[1], task[2], task[3], task[4]
    return {
        "profile_hex": hx,
        "arc_pins": sorted([pin[0], list(pin[1]), int(pin[2]), int(pin[3])] for pin in arc_pins),
        "gap_pins": sorted([int(g[0]), int(g[1])] for g in gap_pins),
        "route_pins": sorted([list(u), int(m)] for u, m in route_pins),
    }


def write_canonical_leaves_inventory(out_path: Path, manifest_path: Path = DEFAULT_MANIFEST) -> dict[str, Any]:
    """Audits both trees independently and writes the canonical 442-leaf pin inventory JSON."""
    audit = audit_partition_and_manifest(manifest_path, canonical_leaves_path=None)
    entries: dict[str, list[dict[str, Any]]] = {}
    for tag, global_idx, class_idx in (("2559", 5727, 2550), ("144", 5726, 2549)):
        tasks = build_exact_leaf_tasks(tag)
        entries[tag] = [
            {"label": t[0], **_canonical_leaf_pins_json(t)}
            for t in tasks
        ]
    payload = {
        "description": "Canonical audited inventory of all 442 terminal leaf pin-sets for profiles #2559 (151 leaves) and #144 (291 leaves) of Brandimarte mk10 at H = 191.",
        "mk10_sha256": audit["mk10_sha256"],
        "manifest_sha256": audit["manifest_sha256"],
        "horizon": HORIZON,
        "profile_index_definitions": {
            "144": {
                "hex": HX_144,
                "ckey": "(12, 1, 0, 0)",
                "global_0based_index_in_13597": 5726,
                "class_0based_index_in_6238": 2549,
                "leaf_count": 291,
            },
            "2559": {
                "hex": HX_2559,
                "ckey": "(12, 1, 0, 0)",
                "global_0based_index_in_13597": 5727,
                "class_0based_index_in_6238": 2550,
                "leaf_count": 151,
            },
        },
        "total_leaves": len(entries["2559"]) + len(entries["144"]),
        "leaves": entries,
    }
    raw_text = json.dumps(payload, indent=2) + "\n"
    out_path.write_text(raw_text, encoding="utf-8")
    return {"path": str(out_path), "sha256": hashlib.sha256(raw_text.encode("utf-8")).hexdigest(), "total_leaves": payload["total_leaves"]}


def _loads_unique_json(path: Path) -> Any:
    return ub_val.loads_unique_json(path.read_bytes())


def _parse_raw_mk10_independent(raw_bytes: bytes) -> tuple[str, dict[tuple[int, int], tuple[tuple[int, int], ...]]]:
    """Independent raw parser verifying SHA-256, 240 ops, 716 alternatives, and unique M12 signature."""
    sha = hashlib.sha256(raw_bytes).hexdigest()
    _require(sha == EXPECTED_MK10_SHA256, f"mk10.txt SHA-256 mismatch: {sha}")
    lines = raw_bytes.decode("ascii").splitlines()
    _require(list(map(int, lines[0].split())) == [20, 15] and len(lines) == 21, "Unexpected mk10.txt header/lines")
    sig: dict[tuple[int, int], tuple[tuple[int, int], ...]] = {}
    total_alts = 0
    for j, line in enumerate(lines[1:]):
        it = iter(map(int, line.split()))
        for k in range(next(it)):
            n_alts = next(it)
            pairs = sorted((next(it), next(it)) for _ in range(n_alts))
            _require(bool(pairs) and len(dict(pairs)) == len(pairs), f"Empty or duplicate options on {(j, k)}")
            _require(all(0 <= m < 15 and d > 0 for m, d in pairs), f"Invalid (m, d) on {(j, k)}")
            sig[(j, k)] = tuple(pairs)
            total_alts += len(pairs)
        _require(next(it, None) is None, f"Trailing tokens on job line {j}")
    _require(len(sig) == 240 and total_alts == 716, f"Expected 240 ops / 716 alts, got {len(sig)} / {total_alts}")
    _require(list(sig.values()).count(M12_SIG) == 13, "Unexpected M12 signature cardinality")
    _require({g for g in sig.values() if 12 in dict(g)} == {M12_SIG}, "Unexpected M12-eligible signatures")
    return sha, sig


def _reconstruct_independent_options(
    sig: dict[tuple[int, int], tuple[tuple[int, int], ...]],
    entry: dict[str, Any],
) -> tuple[Any, set[tuple[Any, ...]]]:
    """Independently reconstructs admissible arcs and per-parent valid split options from raw data + hex."""
    counts = Counter(sig.values())
    keys = sorted((g, m) for g in counts for m, _ in g)
    raw_hex = entry["hex"]
    _require(isinstance(raw_hex, str), "Profile hex must be a string")
    pb = bytes.fromhex(raw_hex)
    _require(len(pb) == len(keys), f"Profile #{entry['idx']} hex byte length mismatch: {len(pb)} != {len(keys)}")
    p = dict(zip(keys, pb, strict=True))
    for g, n in counts.items():
        _require(sum(p[(g, m)] for m, _ in g) == n, f"Profile #{entry['idx']} group sum mismatch for {g}")
    cl = tuple(p[(M12_SIG, m)] for m in (12, 4, 2, 0))
    _require(str(cl) == entry["ckey"], f"Profile #{entry['idx']} class mismatch: {cl} != {entry['ckey']}")

    b = {u: {m: d for m, d in g if p[(g, m)] > 0} for u, g in sig.items()}
    job_lens = Counter(j for j, _k in sig)
    head: dict[tuple[int, int], int] = {}
    tail: dict[tuple[int, int], int] = {}
    for j, n in job_lens.items():
        dmin = [min(b[(j, k)].values()) for k in range(n)]
        for k in range(n):
            head[(j, k)] = sum(dmin[:k])
            tail[(j, k)] = sum(dmin[k + 1 :])

    times: defaultdict[int, list[int]] = defaultdict(list)
    for (g, m), v in p.items():
        if v > 0:
            times[m] += [dict(g)[m]] * v
    slack = {m: HORIZON - sum(ds) for m, ds in times.items()}
    _require(min(slack.values()) >= 0, f"Profile #{entry['idx']} overloaded machine")
    _require(
        sorted(m for m, sl in slack.items() if sl == 0) == sorted(entry["zero_slack_machines"]),
        f"Profile #{entry['idx']} zero_slack_machines manifest mismatch",
    )
    _require(
        sorted(m for m, sl in slack.items() if sl == 1) == sorted(entry["slack1_machines"]),
        f"Profile #{entry['idx']} slack1_machines manifest mismatch",
    )

    @lru_cache(maxsize=None)
    def slots(m: int, d: int) -> int:
        ds = times[m].copy()
        ds.remove(d)
        bits = (1 << (slack[m] + 1)) - 1
        for dur in ds:
            bits |= bits << dur
        return bits

    incoming: defaultdict[tuple[int, int], set[tuple[Any, ...]]] = defaultdict(set)
    outgoing: defaultdict[tuple[int, int], set[tuple[Any, ...]]] = defaultdict(set)
    arcs: set[tuple[Any, ...]] = set()
    for u, opts in b.items():
        for m, d in opts.items():
            mask = slots(m, d)
            for t in range(head[u], HORIZON - d - tail[u] + 1):
                if (mask >> t) & 1:
                    arc = ("arc", u, m, t)
                    arcs.add(arc)
                    outgoing[(m, t)].add(arc)
                    incoming[(m, t + d)].add(arc)

    # Independent verification of all M5 Two-Way Closer Lemma hypotheses (including |J_15| == 14)
    last_op = (15, 13)
    pen_ops = {(8, 9), (14, 10)}
    cands = lambda z: {u for u in sig if 5 in b[u] and tail[u] <= z}
    _require(
        slack[5] == 1 and cands(1) == {last_op} and cands(12) == pen_ops | {last_op},
        f"Profile #{entry['idx']} M5 tail hypotheses failed",
    )
    _require(
        b[last_op][5] == 11 and job_lens[15] == 14 and len(times[5]) >= 2,
        f"Profile #{entry['idx']} M5 final-op hypotheses failed",
    )
    for j, k in pen_ops:
        v = (j, k + 1)
        _require(b[(j, k)][5] == 5 and job_lens[j] == k + 2, f"Profile #{entry['idx']} M5 penultimate op failed")
        for m, d in b[v].items():
            _require(m != 5 and d <= 11, f"Profile #{entry['idx']} M5 job successor failed")
            _require(
                all(opts[m] + tail[w] > 12 - d for w, opts in b.items() if w != v and m in opts),
                f"Profile #{entry['idx']} M5 machine-successor exclusion failed",
            )
    root_opts = {("arc", u, 5, 175) for u in pen_ops}
    _require(root_opts <= arcs, f"Profile #{entry['idx']} missing M5 root arcs")

    def options(question: str, parent: frozenset[tuple[Any, ...]]) -> set[tuple[Any, ...]]:
        if question == "M5":
            return set(root_opts)
        if question.startswith("R"):
            g = {"R28": G28, "R89": G89}[question]
            _require(p[(g, 8)] == 1, f"Profile #{entry['idx']} expected p[(g, 8)] == 1 for {question}")
            return {("route", u, 8) for u in sig if sig[u] == g}
        m, t = map(int, question[1:].split("."))
        enters = question[0] == "I"
        _require(question[0] in ("I", "O"), f"Unknown split question {question!r}")
        if 0 < t < HORIZON:
            # Zero slack alone never proves an interior tick boundary; require an inherited opposite-side arc.
            other = outgoing if enters else incoming
            _require(
                bool(parent & other[(m, t)]),
                f"Profile #{entry['idx']} interior split {question} lacks inherited opposite-side boundary arc on parent {sorted(parent)}",
            )
        else:
            _require(t == (HORIZON if enters else 0), f"Invalid endpoint split direction {question}")
        choices = set((incoming if enters else outgoing)[(m, t)])
        if slack[m] > 0:
            _require(
                enters and m == 5 and t in (170, 175),
                f"Unexpected positive-slack split {question} with slack[{m}]={slack[m]}",
            )
            choices.add(("gap", m, t - 1))
        _require(bool(choices), f"Empty split option set for {question}")
        return choices

    return options, arcs


def _parse_jsonl_line_strict(line: str, line_no: int, context: str) -> dict[str, Any]:
    """Parses one JSONL line strictly (rejecting truncated JSON, non-objects, and duplicate keys)."""
    try:
        obj = ub_val.loads_unique_json(line.encode("utf-8"))
    except json.JSONDecodeError as exc:
        raise ValueError(f"[HARD2 AUDIT FAIL] {context} line {line_no}: malformed/truncated JSONL ({exc})") from exc
    _require(isinstance(obj, dict), f"{context} line {line_no}: JSONL record must be a JSON object")
    return obj


def _audit_canonical_leaves_file(
    canon_path: Path,
    expected_mk10_sha: str,
    expected_manifest_sha: str,
    tasks_by_tag: dict[str, list[tuple[Any, ...]]],
) -> str:
    """Audits hard2_canonical_leaves_442.json for exact metadata, profile index definitions, and all 442 leaf pin-sets."""
    _require(canon_path.exists(), f"Missing canonical leaves inventory: {canon_path}")
    raw_bytes = canon_path.read_bytes()
    payload = ub_val.loads_unique_json(raw_bytes)
    _require(isinstance(payload, dict), "Canonical leaves inventory must be a JSON object")
    _require(payload.get("mk10_sha256") == expected_mk10_sha, "Canonical leaves mk10_sha256 mismatch")
    _require(payload.get("manifest_sha256") == expected_manifest_sha, "Canonical leaves manifest_sha256 mismatch")
    _require(payload.get("horizon") == HORIZON, f"Canonical leaves horizon mismatch: {payload.get('horizon')!r}")
    _require(payload.get("total_leaves") == 442, f"Canonical leaves total_leaves mismatch: {payload.get('total_leaves')!r}")
    expected_defs = {
        "144": {
            "hex": HX_144,
            "ckey": "(12, 1, 0, 0)",
            "global_0based_index_in_13597": 5726,
            "class_0based_index_in_6238": 2549,
            "leaf_count": 291,
        },
        "2559": {
            "hex": HX_2559,
            "ckey": "(12, 1, 0, 0)",
            "global_0based_index_in_13597": 5727,
            "class_0based_index_in_6238": 2550,
            "leaf_count": 151,
        },
    }
    _require(payload.get("profile_index_definitions") == expected_defs, "Canonical leaves profile_index_definitions mismatch")
    leaves_obj = payload.get("leaves")
    _require(isinstance(leaves_obj, dict) and set(leaves_obj.keys()) == {"2559", "144"}, "Canonical leaves keys must be {'2559', '144'}")
    for tag in ("2559", "144"):
        expected_list = [{"label": t[0], **_canonical_leaf_pins_json(t)} for t in tasks_by_tag[tag]]
        _require(leaves_obj[tag] == expected_list, f"Canonical leaves inventory mismatch on profile #{tag}")
    return hashlib.sha256(raw_bytes).hexdigest()


def audit_partition_and_manifest(
    manifest_path: Path = DEFAULT_MANIFEST,
    *,
    tasks_by_tag: dict[str, list[tuple[Any, ...]]] | None = None,
    canonical_leaves_path: Path | None = DEFAULT_CANONICAL_LEAVES,
) -> dict[str, Any]:
    """Independently audits the task generator, structural manifest, and canonical 442-leaf inventory for `#2559` and `#144`.

    Verifies exact per-parent child sets, inherited constraints, duplicate/swapped-pin rejection,
    manifest level counts, and (when present/requested) exact equality against `hard2_canonical_leaves_442.json`.
    """
    sha, sig = _parse_raw_mk10_independent(MK10_PATH.read_bytes())
    manifest = _loads_unique_json(manifest_path)
    _require(isinstance(manifest, dict), "Manifest must be a JSON object")
    _require(manifest.get("mk10_sha256") == sha, f"Manifest mk10_sha256 mismatch: {manifest.get('mk10_sha256')!r}")
    _require(manifest.get("horizon") == HORIZON, f"Manifest horizon mismatch: {manifest.get('horizon')!r}")
    profiles = manifest.get("profiles")
    _require(isinstance(profiles, list) and sorted(x["idx"] for x in profiles) == [144, 2559], "Manifest must list profiles [144, 2559]")

    report: dict[str, Any] = {
        "mk10_sha256": sha,
        "manifest_sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        "canonical_leaves_sha256": None,
        "profiles": {},
    }
    audited_tasks: dict[str, list[tuple[Any, ...]]] = {}
    for entry in profiles:
        tag = int(entry["idx"])
        tag_s = str(tag)
        expected_hx = HX_2559 if tag == 2559 else HX_144
        _require(entry["hex"] == expected_hx, f"Profile #{tag} hex mismatch against constant")
        options, arcs = _reconstruct_independent_options(sig, entry)
        tasks = build_exact_leaf_tasks(tag_s) if tasks_by_tag is None else tasks_by_tag[tag_s]
        audited_tasks[tag_s] = tasks

        labels: set[str] = set()
        leaves: list[frozenset[tuple[Any, ...]]] = []
        for task in tasks:
            label, hx, forced, gaps, routes = task[0], task[1], task[2], task[3], task[4]
            _require(hx == entry["hex"], f"Profile #{tag} task {label!r} has wrong hex")
            _require(isinstance(label, str) and label not in labels, f"Profile #{tag} duplicate/invalid label {label!r}")
            labels.add(label)
            _require(set(forced) <= arcs, f"Profile #{tag} task {label!r} contains unknown arc(s): {set(forced) - arcs}")
            pins = list(forced) + [("gap", m, t) for m, t in gaps] + [("route", u, m) for u, m in routes]
            _require(len(set(pins)) == len(pins), f"Profile #{tag} task {label!r} contains duplicate pin(s)")
            leaves.append(frozenset(pins))
        _require(len(leaves) == len(set(leaves)), f"Profile #{tag} contains duplicate leaf pin-sets (same pins under different labels)")

        frontier: dict[frozenset[tuple[Any, ...]], list[frozenset[tuple[Any, ...]]]] = {frozenset(): leaves}
        stats: list[tuple[int, int, int]] = []
        for lv_idx, level_spec in enumerate(INDEPENDENT_LEVEL_QUESTIONS[tag]):
            _require(bool(frontier), f"Profile #{tag} premature termination before level {lv_idx} ({level_spec})")
            pending: dict[frozenset[tuple[Any, ...]], list[frozenset[tuple[Any, ...]]]] = {}
            closed_cnt = 0
            for parent, paths in frontier.items():
                factors = [options(q, parent) for q in level_spec.split()]
                children: defaultdict[tuple[Any, ...], list[frozenset[tuple[Any, ...]]]] = defaultdict(list)
                for path in paths:
                    picked = [f & path for f in factors]
                    _require(
                        all(len(x) == 1 for x in picked),
                        f"Profile #{tag} level {lv_idx} ({level_spec}) parent {sorted(parent)}: leaf {sorted(path)} has non-unique factor choices {[sorted(x) for x in picked]}",
                    )
                    key = tuple(next(iter(x)) for x in picked)
                    children[key].append(path)
                expected = set(itertools.product(*factors))
                actual_keys = set(children.keys())
                if actual_keys != expected:
                    missing = sorted(expected - actual_keys)
                    extra = sorted(actual_keys - expected)
                    raise ValueError(
                        f"[HARD2 AUDIT FAIL] Profile #{tag} level {lv_idx} ({level_spec}) parent {sorted(parent)}: "
                        f"child set mismatch | missing={missing[:5]} (n={len(missing)}) | extra={extra[:5]} (n={len(extra)})"
                    )
                for key, sub in children.items():
                    child = parent.union(key)
                    _require(
                        len(child) == len(parent) + len(key),
                        f"Profile #{tag} level {lv_idx} ({level_spec}): repeated decision {key} on parent {sorted(parent)}",
                    )
                    if child in sub:
                        _require(len(sub) == 1, f"Profile #{tag} level {lv_idx}: leaf {sorted(child)} is also an ancestor")
                        closed_cnt += 1
                    else:
                        _require(child not in pending, f"Profile #{tag} level {lv_idx}: duplicate forwarded subtree {sorted(child)}")
                        pending[child] = sub
            stats.append((closed_cnt + len(pending), closed_cnt, len(pending)))
            frontier = pending

        _require(not frontier, f"Profile #{tag} unexpanded frontier remaining after final level: {len(frontier)}")
        _require(sum(s[1] for s in stats) == len(leaves), f"Profile #{tag} leaf accounting mismatch")

        l12_sublevels = None
        if tag == 144:
            a_stat, b_stat = stats[12], stats[13]
            l12_sublevels = [a_stat, b_stat]
            stats[12:14] = [(a_stat[1] + b_stat[0], a_stat[1] + b_stat[1], b_stat[2])]

        _require(
            len(leaves) == entry["total_leaves_closed"] == entry.get("structural_terminal_leaves", entry["total_leaves_closed"]),
            f"Profile #{tag} manifest leaf count mismatch: reconstructed={len(leaves)} vs manifest={entry['total_leaves_closed']}",
        )
        _require(len(entry["levels"]) == len(stats), f"Profile #{tag} manifest level count mismatch")
        for lv_i, (row, actual_t) in enumerate(zip(entry["levels"], stats, strict=True)):
            reported = (row["total_children"], row["closed_children"], row["forwarded_children"])
            if reported != actual_t:
                raise ValueError(
                    f"[HARD2 AUDIT FAIL] Profile #{tag} manifest L{lv_i} mismatch: "
                    f"manifest={reported} vs independently reconstructed={actual_t}"
                )
            if tag == 144 and lv_i == 12 and "sublevels" in row:
                _require(l12_sublevels is not None and len(row["sublevels"]) == 2, "Profile #144 L12 sublevels invalid")
                for sub_row, sub_actual in zip(row["sublevels"], l12_sublevels, strict=True):
                    sub_rep = (sub_row["total_children"], sub_row["closed_children"], sub_row["forwarded_children"])
                    _require(sub_rep == sub_actual, f"Profile #144 L12 sublevel mismatch: {sub_rep} != {sub_actual}")

        report["profiles"][tag_s] = {
            "hex": entry["hex"],
            "ckey": entry["ckey"],
            "admissible_arcs": len(arcs),
            "unique_structural_leaves": len(leaves),
            "level_stats": [list(s) for s in stats],
        }
    if tasks_by_tag is None and canonical_leaves_path is not None:
        report["canonical_leaves_sha256"] = _audit_canonical_leaves_file(
            canonical_leaves_path,
            report["mk10_sha256"],
            report["manifest_sha256"],
            audited_tasks,
        )
    return report


def _solve_leaf_worker(args: tuple[Any, ...]) -> dict[str, Any]:
    """Solves one exact leaf of #2559 or #144 from scratch with explicit forced-arc / gap / routing pins."""
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    label, hx, arc_pins, gap_pins, route_pins, tl_s, seed = args
    t0 = time.perf_counter()
    _sha, jl, raw = ub_val.parse_mk10_raw(MK10_PATH.read_bytes())
    ok, A191, _, _ = p191.run_domain_propagation(jl, raw, H=HORIZON, require_fixed_point=True)
    _require(ok, "Domain propagation failed")
    typ = {u: p191.sig_key(a) for u, a in A191.items()}
    keys = p191.canonical_profile_keys(typ)
    p = dict(zip(keys, bytes.fromhex(hx), strict=True))

    early, c, X, exact_vars, B, _q = p191.build_boolean_flow_model(
        jl, A191, typ, p, H=HORIZON, W=96, use_bidirectional_norm=True
    )
    params = {
        "H": HORIZON,
        "W": 96,
        "use_bidirectional_norm": True,
        "tl_s": float(tl_s),
        "seed": int(seed),
        "num_workers": 1,
        "cp_model_presolve": False,
        "linearization_level": 0,
        "cp_model_probing_level": 0,
        "symmetry_level": 0,
        "max_presolve_iterations": 1,
        "use_sat_inprocessing": True,
    }
    base_rec: dict[str, Any] = {
        "label": label,
        "horizon": HORIZON,
        "mk10_sha256": _sha,
        "profile_hex": hx,
        "arc_pins": sorted([pin[0], list(pin[1]), int(pin[2]), int(pin[3])] for pin in arc_pins),
        "gap_pins": sorted([int(g[0]), int(g[1])] for g in gap_pins),
        "route_pins": sorted([list(u), int(m)] for u, m in route_pins),
        "method": "EXACT_BOOLEAN_FLOW_W96_BIDIR_NORM_TREE_LEAF",
        "solver_params": params,
    }
    if early is not None:
        return {**base_rec, "status": "INFEASIBLE", "wall_s": round(time.perf_counter() - t0, 3), "conflicts": 0, "schedule": None}
    if c is None or X is None or B is None:
        raise RuntimeError(f"Missing model on leaf {label}")

    for pin in arc_pins:
        _require(pin[0] == "arc", f"{label}: unsupported pin type {pin!r}")
        _, u, m, a = pin
        _require((u, m, a) in X, f"{label}: missing arc literal {(u, m, a)}")
        c.add(X[(u, m, a)] == 1)

    for gm, gt in gap_pins:
        # A pinned arc starts at (gm, gt + 1), so flow conservation forces
        # ExactlyOne(entering op arcs at gt + 1, gap_lit[(gm, gt)]).
        # Fixing every entering op arc to 0 uniquely forces gap_lit[(gm, gt)] == 1.
        _require(
            any(pin[0] == "arc" and pin[2] == gm and pin[3] == gt + 1 for pin in arc_pins),
            f"{label}: gap pin {(gm, gt)} requires a pinned arc starting at {(gm, gt + 1)}",
        )
        for (u, m, a), lit in X.items():
            if m == gm and a + B[u][gm] == gt + 1:
                c.add(lit == 0)

    for u_rt, m_rt in route_pins:
        g_rt = typ[u_rt]
        _require(p[(g_rt, m_rt)] == 1, f"{label}: route pin {(u_rt, m_rt)} requires p[(g, m)] == 1")
        has_m = False
        for (uu, mm, _a), lit in X.items():
            if uu == u_rt:
                if mm == m_rt:
                    has_m = True
                else:
                    c.add(lit == 0)
            elif typ[uu] == g_rt and mm == m_rt:
                c.add(lit == 0)
        _require(has_m, f"{label}: missing route literals for {(u_rt, m_rt)}")

    s = cp.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = float(tl_s)
    s.parameters.random_seed = int(seed)
    s.parameters.linearization_level = 0
    s.parameters.cp_model_probing_level = 0
    s.parameters.symmetry_level = 0
    s.parameters.max_presolve_iterations = 1
    s.parameters.cp_model_presolve = False
    st = s.solve(c)
    if st == cp.MODEL_INVALID:
        raise ValueError(f"CP-SAT MODEL_INVALID on leaf {label}: {s.response_stats()}")
    dt = round(time.perf_counter() - t0, 3)
    cf = int(s.num_conflicts)
    if st == cp.INFEASIBLE:
        return {**base_rec, "status": "INFEASIBLE", "wall_s": dt, "conflicts": cf, "schedule": None}
    if st in (cp.OPTIMAL, cp.FEASIBLE):
        ops = [
            {"job_id": u[0], "op_index": u[1], "machine_id": m, "start": a_t, "end": e_t}
            for u, m, a_t, e_t, lit in exact_vars
            if s.value(lit)
        ]
        sched = {"makespan": max((o["end"] for o in ops), default=0), "operations": ops}
        return {**base_rec, "status": "FEASIBLE", "wall_s": dt, "conflicts": cf, "schedule": sched}
    return {**base_rec, "status": "UNKNOWN", "wall_s": dt, "conflicts": cf, "schedule": None}


def build_exact_leaf_tasks(profile_tag: str, *, leaf_tl_s: float = 900.0) -> list[tuple[Any, ...]]:
    """Constructs the exhaustive terminal leaf tasks for `#2559` (151 leaves) or `#144` (291 leaves)."""
    _require(profile_tag in ("2559", "144"), f"Unsupported profile_tag {profile_tag!r}")
    _sha, jl, raw = ub_val.parse_mk10_raw(MK10_PATH.read_bytes())
    ok, A191, _, _ = p191.run_domain_propagation(jl, raw, H=HORIZON, require_fixed_point=True)
    _require(ok, "Domain propagation failed")
    typ = {u: p191.sig_key(a) for u, a in A191.items()}
    keys = p191.canonical_profile_keys(typ)

    hx = HX_2559 if profile_tag == "2559" else HX_144
    p = dict(zip(keys, bytes.fromhex(hx), strict=True))
    early, _, X, _ev, B, q = p191.build_boolean_flow_model(
        jl, A191, typ, p, H=HORIZON, W=96, use_bidirectional_norm=True
    )
    _require(early is None and X is not None and B is not None and q is not None, f"Unexpected early={early}")
    br = p191.get_certified_m05_two_way_split(X, B, q, p, HORIZON)
    _require(br is not None and len(br) == 2 and br[0][0] == (8, 9), "Certified M5 split mismatch")
    loads = {m: sum(cnt * dict(g)[m] for (g, m2), cnt in p.items() if m2 == m) for m in range(15)}
    slk = {m: HORIZON - loads[m] for m in range(15)}

    o4 = sorted((u, m, a) for (u, m, a) in X if m == 4 and a == 0)
    i4_191 = sorted((u, m, a) for (u, m, a) in X if m == 4 and a + B[u][4] == 191)
    o1 = sorted((u, m, a) for (u, m, a) in X if m == 1 and a == 0)
    i1_191 = sorted((u, m, a) for (u, m, a) in X if m == 1 and a + B[u][1] == 191)
    i6_191 = sorted((u, m, a) for (u, m, a) in X if m == 6 and a + B[u][6] == 191)
    o6_0 = sorted((u, m, a) for (u, m, a) in X if m == 6 and a == 0)
    i5_175 = sorted((u, m, a) for (u, m, a) in X if m == 5 and a + B[u][5] == 175)
    i5_170 = sorted((u, m, a) for (u, m, a) in X if m == 5 and a + B[u][5] == 170)
    i4_180 = sorted((u, m, a) for (u, m, a) in X if m == 4 and a + B[u][4] == 180)
    i6_176 = sorted((u, m, a) for (u, m, a) in X if m == 6 and a + B[u][6] == 176)
    i1_180 = sorted((u, m, a) for (u, m, a) in X if m == 1 and a + B[u][1] == 180)

    tasks: list[tuple[Any, ...]] = []
    seed_ctr = [910000 if profile_tag == "2559" else 920000]

    def add_leaf(
        lbl: str,
        arcs: list[Any],
        gaps: list[tuple[int, int]],
        routes: list[tuple[tuple[int, int], int]],
        tl: float | None = None,
    ) -> None:
        seed_ctr[0] += 17
        use_tl = float(leaf_tl_s) if tl is None else max(float(tl), float(leaf_tl_s))
        tasks.append((lbl, hx, list(arcs), list(gaps), list(routes), use_tl, seed_ctr[0]))

    # L0: Certified M5 2-way split: br[1] = (14,10)@175 terminal; br[0] = (8,9)@175 expands.
    u_br0, u_br1 = br[0][0], br[1][0]
    _require(u_br0 == (8, 9) and u_br1 == (14, 10) and (u_br0, 5, 175) in X and (u_br1, 5, 175) in X, "M5 root arcs")
    add_leaf(f"{profile_tag}:L0_br1", [("arc", u_br1, 5, 175)], [], [], tl=max(1800.0, leaf_tl_s))
    base_l0 = [("arc", u_br0, 5, 175)]

    # L1: Exact I[5, 175] + GAP_174 (slk[5] == 1); only (14,10)@[170,175) expands.
    _require(slk[5] == 1 and ((14, 10), 5, 170) in i5_175 and B[(14, 10)][5] == 5, "L1 boundary invariant")
    for u, m, a in i5_175:
        if (u, m, a) != ((14, 10), 5, 170):
            add_leaf(f"{profile_tag}:L1_op_{u}_{a}", base_l0 + [("arc", u, m, a)], [], [])
    add_leaf(f"{profile_tag}:L1_GAP_174", base_l0, [(5, 174)], [])
    base_l1 = base_l0 + [("arc", (14, 10), 5, 170)]

    # L2: Exact zero-slack O[4,0] x I[4,191] (slk[4] == 0); only ((2,0)@[0,5), (1,12)@[180,191)) expands.
    _require(slk[4] == 0 and B[(2, 0)][4] == 5 and B[(1, 12)][4] == 11, "L2 boundary invariant")
    _require(B[(8, 10)][1] == 11 and B[(13, 9)][6] == 15 and B[(4, 12)][4] == 10, "L3/L5/L6 duration invariant")
    for o in o4:
        for i in i4_191:
            if o[0] == (2, 0) and i[0] == (1, 12):
                continue
            add_leaf(f"{profile_tag}:L2_{o[0]}_{i[0]}", base_l1 + [("arc", *o), ("arc", *i)], [], [])
    base_l2 = base_l1 + [("arc", (2, 0), 4, 0), ("arc", (1, 12), 4, 180)]

    if profile_tag == "2559":
        _require(slk[1] == 0 and slk[6] == 0, "#2559 zero-slack invariant")
        l3_keep = [((18, 0), (8, 10), (13, 9)), ((18, 0), (8, 10), (18, 12))]
        l3_kept_arcs = []
        for a1 in o1:
            for b1 in i1_191:
                for b6 in i6_191:
                    if (a1[0], b1[0], b6[0]) in l3_keep:
                        l3_kept_arcs.append((a1, b1, b6))
                    else:
                        add_leaf(f"2559:L3_{a1[0]}_{b1[0]}_{b6[0]}", base_l2 + [("arc", *a1), ("arc", *b1), ("arc", *b6)], [], [])
        _require(len(l3_kept_arcs) == 2, "#2559 L3 kept count")

        l4_keep_o6 = {(1, 0), (4, 0), (8, 0)}
        l4_kept = []
        for a1, b1, b6 in l3_kept_arcs:
            b_l3 = base_l2 + [("arc", *a1), ("arc", *b1), ("arc", *b6)]
            for a6 in o6_0:
                for a5 in i5_170:
                    if b6[0] == (13, 9) and a6[0] in l4_keep_o6 and a5 == ((3, 7), 5, 159):
                        l4_kept.append((a6[0], b_l3 + [("arc", *a6), ("arc", *a5)]))
                    else:
                        add_leaf(f"2559:L4_{b6[0]}_{a6[0]}_{a5[0]}", b_l3 + [("arc", *a6), ("arc", *a5)], [], [])
                add_leaf(f"2559:L4_{b6[0]}_{a6[0]}_GAP169", b_l3 + [("arc", *a6)], [(5, 169)], [])
        _require(len(l4_kept) == 3, "#2559 L4 kept count")

        l5_kept = []
        for o6_op, b_l4 in l4_kept:
            for k4 in i4_180:
                if o6_op in {(1, 0), (8, 0)} and k4[0] == (4, 12):
                    l5_kept.append((o6_op, b_l4 + [("arc", *k4)]))
                else:
                    add_leaf(f"2559:L5_{o6_op}_{k4[0]}", b_l4 + [("arc", *k4)], [], [])
        _require(len(l5_kept) == 2, "#2559 L5 kept count")

        l6_kept = []
        for o6_op, b_l5 in l5_kept:
            for k6 in i6_176:
                if o6_op == (1, 0) and k6[0] == (18, 12):
                    l6_kept.append(b_l5 + [("arc", *k6)])
                else:
                    add_leaf(f"2559:L6_{o6_op}_{k6[0]}", b_l5 + [("arc", *k6)], [], [])
        _require(len(l6_kept) == 1, "#2559 L6 kept count")

        for k1 in i1_180:
            add_leaf(f"2559:L7_{k1[0]}", l6_kept[0] + [("arc", *k1)], [], [])
        _require(len(tasks) == 151, f"#2559 expected 151 leaves, got {len(tasks)}")
        return tasks

    # ==================== PROFILE #144 (291 TERMINAL LEAVES) ====================
    _require(slk[1] == 0 and slk[4] == 0 and slk[6] == 0 and slk[9] == 0, "#144 zero-slack invariant")
    _require(
        B[(9, 0)][9] == 5
        and B[(0, 11)][9] == 7
        and B[(2, 10)][1] == 5
        and B[(17, 9)][1] == 5
        and B[(5, 10)][4] == 15
        and B[(6, 9)][4] == 15,
        "#144 boundary duration invariants",
    )
    _require(p[(G89, 8)] == 1 and p[(G28, 8)] == 1, "#144 routing multiplicity invariants")
    o9_0 = sorted((u, m, a) for (u, m, a) in X if m == 9 and a == 0)
    i9_191 = sorted((u, m, a) for (u, m, a) in X if m == 9 and a + B[u][9] == 191)
    i4_170 = sorted((u, m, a) for (u, m, a) in X if m == 4 and a + B[u][4] == 170)
    o4_5 = sorted((u, m, a) for (u, m, a) in X if m == 4 and a == 5)
    i9_184 = sorted((u, m, a) for (u, m, a) in X if m == 9 and a + B[u][9] == 184)
    i4_155 = sorted((u, m, a) for (u, m, a) in X if m == 4 and a + B[u][4] == 155)
    o9_5 = sorted((u, m, a) for (u, m, a) in X if m == 9 and a == 5)
    i1_175 = sorted((u, m, a) for (u, m, a) in X if m == 1 and a + B[u][1] == 175)
    ops_89 = sorted(u for u in A191 if typ[u] == G89)
    ops_28 = sorted(u for u in A191 if typ[u] == G28)

    b_l3_144 = None
    for a1 in o1:
        for b1 in i1_191:
            for b6 in i6_191:
                if (a1[0], b1[0], b6[0]) == ((18, 0), (8, 10), (13, 9)):
                    b_l3_144 = base_l2 + [("arc", *a1), ("arc", *b1), ("arc", *b6)]
                else:
                    add_leaf(f"144:L3_{a1[0]}_{b1[0]}_{b6[0]}", base_l2 + [("arc", *a1), ("arc", *b1), ("arc", *b6)], [], [])
    _require(b_l3_144 is not None, "#144 L3 kept")

    l4_kept_144 = []
    for a6 in o6_0:
        for a9 in o9_0:
            if a6[0] in {(1, 0), (8, 0), (15, 0)} and a9[0] == (9, 0):
                l4_kept_144.append((a6[0], b_l3_144 + [("arc", *a6), ("arc", *a9)]))
            else:
                add_leaf(f"144:L4_{a6[0]}_{a9[0]}", b_l3_144 + [("arc", *a6), ("arc", *a9)], [], [])
    _require(len(l4_kept_144) == 3, "#144 L4 kept")

    l5_kept_144 = []
    for o6_op, b_l4 in l4_kept_144:
        for b9 in i9_191:
            for a5 in i5_170:
                if b9[0] == (0, 11) and a5 == ((3, 7), 5, 159):
                    l5_kept_144.append((o6_op, b_l4 + [("arc", *b9), ("arc", *a5)]))
                else:
                    add_leaf(f"144:L5_{o6_op}_{b9[0]}_{a5[0]}", b_l4 + [("arc", *b9), ("arc", *a5)], [], [])
            add_leaf(f"144:L5_{o6_op}_{b9[0]}_GAP169", b_l4 + [("arc", *b9)], [(5, 169)], [])
    _require(len(l5_kept_144) == 3, "#144 L5 kept")

    l6_kept_144 = []
    for o6_op, b_l5 in l5_kept_144:
        for k4 in i4_180:
            if o6_op in {(1, 0), (8, 0)} and k4[0] == (4, 12):
                l6_kept_144.append((o6_op, b_l5 + [("arc", *k4)]))
            else:
                add_leaf(f"144:L6_{o6_op}_{k4[0]}", b_l5 + [("arc", *k4)], [], [])
    _require(len(l6_kept_144) == 2, "#144 L6 kept")

    l7_kept_144 = []
    for o6_op, b_l6 in l6_kept_144:
        for k6 in i6_176:
            if o6_op == (1, 0) and k6[0] == (18, 12):
                l7_kept_144.append(b_l6 + [("arc", *k6)])
            else:
                add_leaf(f"144:L7_{o6_op}_{k6[0]}", b_l6 + [("arc", *k6)], [], [])
    _require(len(l7_kept_144) == 1, "#144 L7 kept")

    l8_kept_144 = []
    for k1 in i1_180:
        if k1[0] in {(2, 10), (17, 9)}:
            l8_kept_144.append((k1[0], l7_kept_144[0] + [("arc", *k1)]))
        else:
            add_leaf(f"144:L8_{k1[0]}", l7_kept_144[0] + [("arc", *k1)], [], [])
    _require(len(l8_kept_144) == 2, "#144 L8 kept")

    l9_kept_144 = []
    for k1_op, b_l8 in l8_kept_144:
        for k4 in i4_170:
            if k4[0] == (5, 10):
                l9_kept_144.append((k1_op, b_l8 + [("arc", *k4)]))
            else:
                add_leaf(f"144:L9_{k1_op}_{k4[0]}", b_l8 + [("arc", *k4)], [], [])
    _require(len(l9_kept_144) == 2, "#144 L9 kept")

    l10_kept_144 = []
    for k1_op, b_l9 in l9_kept_144:
        for a4 in o4_5:
            for b9 in i9_184:
                if a4[0] == (9, 1) and b9[0] == (7, 12):
                    l10_kept_144.append((k1_op, b_l9 + [("arc", *a4), ("arc", *b9)]))
                else:
                    add_leaf(f"144:L10_{k1_op}_{a4[0]}_{b9[0]}", b_l9 + [("arc", *a4), ("arc", *b9)], [], [])
    _require(len(l10_kept_144) == 2, "#144 L10 kept")

    # L11: I[4,155] on both parents; only (6,9)@[140,155) expands (duration 15, ends at 155).
    l11_kept_144 = []
    for k1_op, b_l10 in l10_kept_144:
        for k4 in i4_155:
            if k4[0] == (6, 9):
                _require(k4 == ((6, 9), 4, 140), f"Unexpected L11 arc {k4}")
                l11_kept_144.append((k1_op, b_l10 + [("arc", *k4)]))
            else:
                add_leaf(f"144:L11_{k1_op}_{k4[0]}", b_l10 + [("arc", *k4)], [], [])
    _require(len(l11_kept_144) == 2, "#144 L11 kept")

    # L12: Sequential zero-slack boundary splits O[9,5] (forces (10,0)@5) then I[1,175] (forces (3,8)@170).
    _require(((10, 0), 9, 5) in o9_5 and ((3, 8), 1, 170) in i1_175, "#144 L12 boundary membership")
    l12_kept_144 = []
    for k1_op, b_l11 in l11_kept_144:
        for a9 in o9_5:
            if a9 != ((10, 0), 9, 5):
                add_leaf(f"144:L12_O95_{k1_op}_{a9[0]}", b_l11 + [("arc", *a9)], [], [])
        b_o95 = b_l11 + [("arc", (10, 0), 9, 5)]
        for b1 in i1_175:
            if b1 != ((3, 8), 1, 170):
                add_leaf(f"144:L12_I175_{k1_op}_{b1[0]}", b_o95 + [("arc", *b1)], [], [])
        l12_kept_144.append((k1_op, b_o95 + [("arc", (3, 8), 1, 170)]))

    # L13: Exact 1-op routing partition p[(G89, 8)] == 1 (13 ops) -> 16 terminal, 10 expand to L14.
    l13_expand = {(0, 9), (1, 11), (13, 6), (14, 8), (15, 10)}
    l13_kept_144 = []
    for k1_op, b_l12 in l12_kept_144:
        for u89 in ops_89:
            if u89 in l13_expand:
                l13_kept_144.append((k1_op, u89, b_l12))
            else:
                add_leaf(f"144:L13_G89_{k1_op}_{u89}", b_l12, [], [(u89, 8)])
    _require(len(l13_kept_144) == 10, "#144 L13 kept")

    # L14: Exact 1-op routing partition p[(G28, 8)] == 1 (8 ops) -> 80 terminal leaves.
    for k1_op, u89, b_l12 in l13_kept_144:
        for u28 in ops_28:
            add_leaf(f"144:L14_G28_{k1_op}_{u89}_{u28}", b_l12, [], [(u89, 8), (u28, 8)])

    _require(len(tasks) == 291, f"#144 expected 291 leaves, got {len(tasks)}")
    return tasks


def verify_profile_live(
    profile_tag: str,
    *,
    workers: int = 12,
    dry_run: bool = False,
    manifest_path: Path = DEFAULT_MANIFEST,
    out_jsonl: Path | None = None,
    resume_jsonl: Path | None = None,
    leaf_tl_s: float = 900.0,
    run_id: str | None = None,
    overwrite: bool = False,
) -> dict[str, Any]:
    """Runs the independent structural audit first, then optionally solves all leaves live."""
    t0 = time.perf_counter()
    audit = audit_partition_and_manifest(manifest_path)
    tasks = build_exact_leaf_tasks(profile_tag, leaf_tl_s=leaf_tl_s)
    if dry_run:
        info = audit["profiles"][profile_tag]
        print(
            f"  [STRUCTURAL DRY-RUN PASS] Profile #{profile_tag}: {info['admissible_arcs']} admissible arcs, "
            f"{info['unique_structural_leaves']} unique terminal leaves, manifest, canonical 442-leaf inventory, "
            f"and all per-parent child sets verified (structure ONLY; zero CP-SAT solve calls executed).",
            flush=True,
        )
        return {"profile": profile_tag, "n_leaves": len(tasks), "dry_run": True, "audit": info}

    active_run_id = run_id or f"hard2-{profile_tag}-{uuid.uuid4().hex[:12]}"
    code_hashes = get_code_hashes()
    expected_pins_by_label = {t[0]: _canonical_leaf_pins_json(t) for t in tasks}

    already_closed: dict[str, dict[str, Any]] = {}
    if resume_jsonl is not None and resume_jsonl.exists():
        for line_no, line in enumerate(resume_jsonl.read_text(encoding="utf-8").splitlines(), 1):
            if not line.strip():
                continue
            rec = _parse_jsonl_line_strict(line, line_no, f"Resume leaf log #{profile_tag}")
            st = rec.get("status")
            lbl = rec.get("label")
            _require(st != "FEASIBLE", f"Resume line {line_no}: contradictory/counterexample FEASIBLE record on leaf {lbl!r}")
            if st != "INFEASIBLE":
                continue
            _require(lbl in expected_pins_by_label, f"Resume line {line_no}: unknown leaf label {lbl!r} for #{profile_tag}")
            _require(rec.get("mk10_sha256") == audit["mk10_sha256"], f"Resume line {line_no}: mk10_sha256 mismatch")
            _require(rec.get("manifest_sha256") == audit["manifest_sha256"], f"Resume line {line_no}: manifest_sha256 mismatch")
            _require(rec.get("code_sha256") == code_hashes, f"Resume line {line_no}: code_sha256 mismatch (stale verifier code)")
            _require(rec.get("horizon") == HORIZON, f"Resume line {line_no}: horizon mismatch")
            exp_p = expected_pins_by_label[lbl]
            rec_p = {
                "profile_hex": rec.get("profile_hex"),
                "arc_pins": rec.get("arc_pins"),
                "gap_pins": rec.get("gap_pins"),
                "route_pins": rec.get("route_pins"),
            }
            _require(rec_p == exp_p, f"Resume line {line_no}: canonical pin mismatch on leaf {lbl!r}")
            already_closed[lbl] = rec

    pending_tasks = [t for t in tasks if t[0] not in already_closed]
    print(
        f"=== [LIVE HARD-2 VERIFY #{profile_tag}] Total leaves={len(tasks)} "
        f"(resumed INFEASIBLE={len(already_closed)}, to solve={len(pending_tasks)}, workers={workers}, run_id={active_run_id}) ===",
        flush=True,
    )

    records_by_label: dict[str, dict[str, Any]] = dict(already_closed)
    failed_labels: list[str] = []
    feasible_records: list[dict[str, Any]] = []
    out_f = None
    if out_jsonl is not None:
        out_jsonl.parent.mkdir(parents=True, exist_ok=True)
        resuming_same = resume_jsonl is not None and resume_jsonl.resolve() == out_jsonl.resolve()
        if out_jsonl.exists() and not resuming_same and not overwrite:
            raise ValueError(
                f"[HARD2 AUDIT FAIL] Refusing to overwrite existing log {out_jsonl} without --resume-jsonl or --overwrite."
            )
        mode = "a" if resuming_same else "w"
        out_f = out_jsonl.open(mode, encoding="utf-8")
        if mode == "w":
            for rec in already_closed.values():
                out_f.write(json.dumps(rec) + "\n")
            out_f.flush()

    try:
        if pending_tasks:
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
                for done_i, rec in enumerate(ex.map(_solve_leaf_worker, pending_tasks, chunksize=1), 1):
                    rec["run_id"] = active_run_id
                    rec["manifest_sha256"] = audit["manifest_sha256"]
                    rec["code_sha256"] = code_hashes
                    rec["recorded_at_utc"] = datetime.now(timezone.utc).isoformat()
                    if out_f is not None:
                        out_f.write(json.dumps(rec) + "\n")
                        out_f.flush()
                    records_by_label[rec["label"]] = rec
                    if rec["status"] == "FEASIBLE":
                        feasible_records.append(rec)
                        _sha, jl, jobs = ub_val.parse_mk10_raw(MK10_PATH.read_bytes())
                        ub_val.validate_raw_schedule_dict(rec["schedule"], jl, jobs, expected_makespan=None, expected_mk10_sha=None)
                        print(f"  [CRITICAL COUNTEREXAMPLE] VALID H=191 SCHEDULE FOUND ON {rec['label']}!", flush=True)
                    elif rec["status"] != "INFEASIBLE":
                        failed_labels.append(rec["label"])
                        print(f"  [OPEN/UNDECIDED] {rec['label']}: status={rec['status']} ({rec['wall_s']}s, conf={rec['conflicts']:,})", flush=True)
                    if done_i % 25 == 0 or done_i == len(pending_tasks):
                        n_inf = sum(1 for r in records_by_label.values() if r["status"] == "INFEASIBLE")
                        print(
                            f"  [#{profile_tag} {done_i:3d}/{len(pending_tasks)} new | {n_inf}/{len(tasks)} INFEASIBLE] "
                            f"wall={time.perf_counter()-t0:.1f}s",
                            flush=True,
                        )
    finally:
        if out_f is not None:
            out_f.close()

    n_inf = sum(1 for r in records_by_label.values() if r["status"] == "INFEASIBLE")
    tot_cf = sum(int(r["conflicts"]) for r in records_by_label.values())
    wall = round(time.perf_counter() - t0, 2)
    _require(not feasible_records, f"Counterexample FEASIBLE schedule found on #{profile_tag}: {[r['label'] for r in feasible_records]}")
    _require(
        n_inf == len(tasks) and not failed_labels,
        f"Profile #{profile_tag} incomplete: {n_inf}/{len(tasks)} INFEASIBLE, undecided={failed_labels[:10]}",
    )
    print(f"  [SOLVER PASS #{profile_tag}] {n_inf}/{len(tasks)} LEAVES PROVED INFEASIBLE ({wall}s, conflicts={tot_cf:,})", flush=True)
    return {
        "profile": profile_tag,
        "n_leaves": len(tasks),
        "closed": n_inf,
        "resumed": len(already_closed),
        "conflicts": tot_cf,
        "wall_s": wall,
    }


def _derive_profile_jsonl_path(base_path: Path | None, profile_tag: str, multi: bool) -> Path | None:
    if base_path is None:
        return None
    if not multi:
        return base_path
    return base_path.with_name(f"{base_path.stem}_{profile_tag}{base_path.suffix}")


def main() -> None:
    ap = argparse.ArgumentParser(description="Structural auditor and live leaf verifier for mk10 H=191 tree profiles (#2559 and #144).")
    ap.add_argument("--profile", choices=["2559", "144", "both"], default="both")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--dry-run", action="store_true", help="Run independent structural & manifest audit only (no solver calls).")
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    ap.add_argument("--out-jsonl", type=Path, default=None, help="Write per-leaf solver records to JSONL (auto-suffixed per profile when --profile both).")
    ap.add_argument("--resume-jsonl", type=Path, default=None, help="Resume strictly verified INFEASIBLE records (auto-suffixed per profile when --profile both).")
    ap.add_argument("--leaf-tl", type=float, default=900.0, help="Per-leaf CP-SAT time limit in seconds (default 900s).")
    ap.add_argument("--overwrite", action="store_true", help="Allow overwriting existing --out-jsonl files without --resume-jsonl.")
    ap.add_argument("--write-canonical-leaves", type=Path, default=None, help="Audit both trees and write canonical 442-leaf JSON inventory.")
    args = ap.parse_args()

    if args.write_canonical_leaves is not None:
        info = write_canonical_leaves_inventory(args.write_canonical_leaves, args.manifest)
        print(f"WRITTEN CANONICAL 442 LEAVES -> {info['path']} (SHA-256: {info['sha256']})", flush=True)
        return

    targets = ["2559", "144"] if args.profile == "both" else [args.profile]
    if args.dry_run:
        audit = audit_partition_and_manifest(args.manifest)
        for tag in targets:
            info = audit["profiles"][tag]
            print(
                f"  [STRUCTURAL DRY-RUN PASS] Profile #{tag}: {info['admissible_arcs']} admissible arcs, "
                f"{info['unique_structural_leaves']} unique terminal leaves, manifest, canonical 442-leaf inventory, "
                f"and all per-parent child sets verified (structure ONLY; zero CP-SAT solve calls executed).",
                flush=True,
            )
        return

    multi = len(targets) > 1
    for tag in targets:
        verify_profile_live(
            tag,
            workers=args.workers,
            dry_run=False,
            manifest_path=args.manifest,
            out_jsonl=_derive_profile_jsonl_path(args.out_jsonl, tag, multi),
            resume_jsonl=_derive_profile_jsonl_path(args.resume_jsonl, tag, multi),
            leaf_tl_s=args.leaf_tl,
            overwrite=args.overwrite,
        )


if __name__ == "__main__":
    main()
