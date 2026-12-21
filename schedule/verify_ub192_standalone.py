#!/usr/bin/env python3
# Copyright (c) 2026 Marek Thomas van der Hoeven (tightbound.ai).
# Licensed under the MIT License (Part A of ../LICENSE).
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this file, to deal in it without restriction, including without limitation
# the rights to use, copy, modify, merge, publish, distribute, sublicense,
# and/or sell copies, subject to including this copyright and permission notice.
# Provided "AS IS", without warranty of any kind.
"""Zero-dependency standalone verifier for Brandimarte mk10 UB = 192 (Python 3 stdlib only).

Validates the raw schedule JSON list directly against raw `data/mk10.txt` before any dictionary
conversion or schedule normalization, using explicit ValueError checks (never `assert`, so
`python3 -O` cannot bypass validation).
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import json
from pathlib import Path
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
MK10_PATH = ROOT / "data/mk10.txt"
SCHEDULE_PATH = ROOT / "schedule/mk10_opt192_schedule.json"
EXPECTED_MK10_SHA256 = "9602d49ab54bb8167723c364fcf88e81dfaaa602a01e823b166b3bc749092c9b"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def loads_unique_json(raw_bytes: bytes) -> Any:
    """Parses UTF-8 JSON while rejecting duplicate keys at every object level."""
    def _no_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, f"Duplicate JSON key rejected: {k!r}")
            out[k] = v
        return out

    return json.loads(raw_bytes.decode("utf-8"), object_pairs_hook=_no_dups)


def parse_mk10_raw(raw_bytes: bytes) -> tuple[str, dict[int, int], dict[tuple[int, int], dict[int, int]]]:
    """Parses raw 0-indexed (or 1-indexed) mk10 instance and checks expected SHA-256."""
    sha = hashlib.sha256(raw_bytes).hexdigest()
    _require(sha == EXPECTED_MK10_SHA256, f"mk10.txt SHA-256 mismatch: {sha}")
    lines = [ln.strip() for ln in raw_bytes.decode("utf-8").splitlines() if ln.strip()]
    _require(len(lines) == 21, f"Expected 21 non-empty lines, got {len(lines)}")
    header = [int(tok) for tok in lines[0].split()[:2]]
    _require(header == [20, 15], f"Unexpected header dimensions: {header}")
    n_jobs, n_machs = header

    toks = " ".join(lines[1:]).split()
    idx = 0
    job_lens: dict[int, int] = {}
    raw_jobs: dict[tuple[int, int], dict[int, int]] = {}
    raw_ms: set[int] = set()
    total_alts = 0
    for j in range(n_jobs):
        n_ops = int(toks[idx])
        idx += 1
        _require(n_ops > 0, f"Empty job {j}")
        job_lens[j] = n_ops
        for k in range(n_ops):
            n_alts = int(toks[idx])
            idx += 1
            _require(n_alts > 0, f"Empty alternative list for op {(j, k)}")
            alts: dict[int, int] = {}
            for _ in range(n_alts):
                m_raw = int(toks[idx])
                dur = int(toks[idx + 1])
                idx += 2
                _require(dur > 0, f"Non-positive duration {dur} for op {(j, k)}")
                _require(m_raw not in alts, f"Duplicate machine {m_raw} for op {(j, k)}")
                raw_ms.add(m_raw)
                alts[m_raw] = dur
                total_alts += 1
            raw_jobs[(j, k)] = alts
    _require(idx == len(toks), f"Trailing tokens in mk10.txt: {idx} != {len(toks)}")
    _require(len(raw_jobs) == 240 and total_alts == 716, f"Expected 240 ops / 716 alts, got {len(raw_jobs)} / {total_alts}")

    offset = 0 if (min(raw_ms) == 0 and max(raw_ms) <= n_machs - 1) else 1
    jobs = {u: {m_raw - offset: dur for m_raw, dur in alts.items()} for u, alts in raw_jobs.items()}
    for u, alts in jobs.items():
        _require(all(0 <= m < n_machs for m in alts), f"Out-of-range machine id on {u}")
    return sha, job_lens, jobs


def validate_raw_schedule_dict(
    payload: Any,
    job_lens: dict[int, int],
    jobs: dict[tuple[int, int], dict[int, int]],
    *,
    expected_makespan: int | None = 192,
    expected_mk10_sha: str | None = EXPECTED_MK10_SHA256,
) -> dict[str, Any]:
    """Validates a raw schedule JSON object before any dictionary collapse or normalization."""
    _require(isinstance(payload, dict), "Schedule payload must be a JSON object")
    if expected_mk10_sha is not None and "mk10_sha256" in payload:
        _require(payload["mk10_sha256"] == expected_mk10_sha, f"Schedule mk10_sha256 mismatch: {payload['mk10_sha256']!r}")
    _require("operations" in payload and isinstance(payload["operations"], list), "Missing 'operations' list")
    ops = payload["operations"]
    _require(len(ops) == len(jobs), f"Expected {len(jobs)} operations, got {len(ops)}")

    seen: dict[tuple[int, int], tuple[int, int, int]] = {}
    by_m: defaultdict[int, list[tuple[int, int, int, int]]] = defaultdict(list)
    req_fields = ("job_id", "op_index", "machine_id", "start", "end")
    for pos, entry in enumerate(ops):
        _require(isinstance(entry, dict), f"Operation entry #{pos} must be a dict")
        for f in req_fields:
            _require(f in entry, f"Operation entry #{pos} missing required field {f!r}")
            _require(type(entry[f]) is int, f"Operation entry #{pos} field {f!r} must be exact int (no bool/float), got {entry[f]!r}")
        j, k, m, st, en = entry["job_id"], entry["op_index"], entry["machine_id"], entry["start"], entry["end"]
        u = (j, k)
        _require(u in jobs, f"Unknown operation {u}")
        _require(u not in seen, f"Duplicate operation {u}")
        _require(m in jobs[u], f"Ineligible machine {m} for operation {u}")
        dur = jobs[u][m]
        _require(st >= 0, f"Negative start time {st} for operation {u}")
        _require(en == st + dur, f"Duration/end mismatch on {u}: end={en} != start({st}) + dur({dur})")
        seen[u] = (m, st, en)
        by_m[m].append((st, en, j, k))

    _require(set(seen.keys()) == set(jobs.keys()), "Operation coverage mismatch")

    prec_count = 0
    for j, n_ops in job_lens.items():
        for k in range(n_ops - 1):
            e_prev = seen[(j, k)][2]
            s_next = seen[(j, k + 1)][1]
            _require(e_prev <= s_next, f"Job {j} precedence violation between op {k} (end {e_prev}) and op {k+1} (start {s_next})")
            prec_count += 1

    adjacent_checks = 0
    pair_checks = 0
    machine_loads = [0] * 15
    for m in range(15):
        ivs = sorted(by_m[m])
        for i in range(len(ivs) - 1):
            _require(
                ivs[i][1] <= ivs[i + 1][0],
                f"Machine M{m} overlap: op {(ivs[i][2], ivs[i][3])} [{ivs[i][0]}, {ivs[i][1]}) vs op {(ivs[i+1][2], ivs[i+1][3])} [{ivs[i+1][0]}, {ivs[i+1][1]})",
            )
            adjacent_checks += 1
        pair_checks += len(ivs) * (len(ivs) - 1) // 2
        machine_loads[m] = sum(e - s for s, e, _, _ in ivs)

    computed_mk = max(e for _, _, e in seen.values())
    if "makespan" in payload:
        _require(type(payload["makespan"]) is int, f"Metadata makespan must be exact int, got {payload['makespan']!r}")
        _require(payload["makespan"] == computed_mk, f"Metadata makespan {payload['makespan']} != computed {computed_mk}")
    if "n_operations" in payload:
        _require(type(payload["n_operations"]) is int and payload["n_operations"] == len(seen), "Metadata n_operations mismatch")
    if "machine_loads" in payload:
        _require(payload["machine_loads"] == machine_loads, f"Metadata machine_loads mismatch: {payload['machine_loads']} != {machine_loads}")
    if expected_makespan is not None:
        _require(computed_mk == expected_makespan, f"Expected makespan {expected_makespan}, computed {computed_mk}")

    return {
        "makespan": computed_mk,
        "n_operations": len(seen),
        "n_precedences": prec_count,
        "n_adjacent_machine_checks": adjacent_checks,
        "n_machine_pairs": pair_checks,
        "machine_loads": machine_loads,
    }


def main() -> None:
    t0 = time.perf_counter()
    sha, job_lens, jobs = parse_mk10_raw(MK10_PATH.read_bytes())
    payload = loads_unique_json(SCHEDULE_PATH.read_bytes())
    summary = validate_raw_schedule_dict(payload, job_lens, jobs, expected_makespan=192, expected_mk10_sha=sha)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    print(
        f"VERIFIED IN {dt_ms:.2f} ms (in-process): Brandimarte mk10 valid integer schedule | "
        f"{summary['n_operations']}/240 ops, {summary['n_precedences']} precedences, "
        f"{summary['n_adjacent_machine_checks']} sorted adjacent interval checks (covering all "
        f"{summary['n_machine_pairs']} machine pairs), 0 violations, makespan = {summary['makespan']}."
    )


if __name__ == "__main__":
    main()
