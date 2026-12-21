# Exact Optimality of Brandimarte `mk10` (`OPT = 192`) — Mixed-License Verification Artifact

This mixed-license research artifact provides the self-contained materials for verifying the exact global optimal makespan of Brandimarte's classical Flexible Job Shop Scheduling Problem (FJSP) benchmark **`brandimarte/mk10`** (Brandimarte, 1993):

$$\mathrm{OPT}(\texttt{brandimarte/mk10}) = 192.$$

| Reference | Lower Bound (LB) | Upper Bound (UB) | Status |
|---|---:|---:|---|
| ScheduleOpt FJSPLib (accessed Dec. 2026) | `189` | `193` | Open (gap `4`) |
| Coupvent des Graviers et al. (Apr. 2025, `arXiv:2504.16106`) | `190` | `193` | Open (gap `3`) |
| **This Work (Marek Thomas van der Hoeven, `tightbound.ai`, Dec. 2026)** | **`192`** | **`192`** | **Closed (`OPT = 192`, solver-trusted LB)** |

---

## Contents

- `data/mk10.txt` — Brandimarte (1993) `mk10` instance in **0-indexed machine encoding** (`20` jobs, `15` nominal machines [`11` active: `0..9, 12`], `240` operations, `716` alternatives, average `2.98` machines/op; SHA-256: `9602d49ab54bb8167723c364fcf88e81dfaaa602a01e823b166b3bc749092c9b`, reproduced under MIT from `github.com/SchedulingLab/fjsp-instances`). It is 100% operation- and duration-isomorphic (all `716` alternatives in identical order under `m_1based = m_0based + 1`) to both:
  - Original 1-indexed **IDSIA `Mk10.fjs`** (`SHA-256: af2f1b273a881f03b20a45f67e5a1ef4a574bd018f20841f6b468700b50895f1`), and
  - **ScheduleOpt FJSPLib `mk10.txt`** (`SHA-256: f926d3522a57571182799de36be8d883f2b9996740a7a05292687edcab6d6d06`).
- `schedule/mk10_opt192_schedule.json` — Complete left-justified (semi-active) `240`-operation integer schedule of makespan **`192`** (`0` violations; SHA-256: `e9540e460e482dd468f538e78fa061233d5a674e7d294635997525ab373043ce`).
- `schedule/verify_ub192_standalone.py` — Zero-dependency Python 3 standard-library validator verifying `UB <= 192` directly on the raw JSON list against raw `data/mk10.txt` (measured `~2.5 ms` in-process excluding interpreter startup on Apple M4 Max / Python `3.13.18`; performs `229` sorted adjacent machine-interval checks covering all `2,677` same-machine pairs; never uses `assert`).
- `proof_lb192/prover_h191.py` — Source-available exact lower-bound primitives (domain propagation, zero-auxiliary dominated linear profile enumerator, prefix/suffix contention & head/tail & unary energetic 0-1 filters, pure-Boolean time-flow encoding, short-window relaxation `2W <= H`, bidirectional normalization, and certified conditional M5 two-way split).
- `proof_lb192/verify_lb192.py` — Clean-room verifier (`--mode self-test` and `--mode verify-all`) starting directly from raw `data/mk10.txt`, with fail-closed `--resume` logging (requiring `--out-dir` and checking top-level JSONL records for duplicate JSON keys, malformed/truncated JSON, top-level `status == "FEASIBLE"`, horizon, profile identity, and current instance/manifest/code hashes) and exact M5 split vs. fallback accounting.
- `proof_lb192/verify_hard2_trees.py` — Independent set-based structural partition auditor (`--dry-run`, executing zero CP-SAT solve calls while also auditing `hard2_canonical_leaves_442.json`), canonical leaf exporter (`--write-canonical-leaves`), and live leaf verifier for the two computationally challenging tree-split profiles (`#2559`: global index `5,727` / class index `2,550`, `151` leaves; `#144`: global index `5,726` / class index `2,549`, `291` leaves).
- `proof_lb192/mk10_lb192_hard2_tree_manifest.json` — Structural partition summary manifest for `#2559` and `#144`. *(Prose erratum preserved unedited in v1 to retain exact cryptographic hash binding to `hard2_canonical_leaves_442.json`, `mk10_lb192_verification_report.json`, and all `14,096` JSONL logs: line 184's explanatory `exact_justification` text for `#144` L12a writes `(10,0)@[5,10)` instead of `(10,0)@[5,14)`; operation `(10,0)` has duration `9` on `M9`, and the model arc `((10,0), 9, 5)`, canonical leaf pins, and all `120` affected leaf refutations use the exact interval `[5, 14)`.)*
- `proof_lb192/hard2_canonical_leaves_442.json` — Canonical audited inventory of all `442` terminal leaf pin-sets (`151` + `291`) with explicit profile index definitions.
- `proof_lb192/mk10_lb192_verification_report.json` — Raw, unedited single-run execution report written directly by the frozen release code (`verify_lb192.py --mode verify-all --workers 12 --out-dir verification_logs` on Python `3.13.18`, `numpy==2.5.5`, stable `ortools==9.15.6755`: `525` classes `n12 <= 8` [`14.31s`], `59/59` `n12 in {9,10}` [`37.04s` enum/filter + `17.98s` refutation = `55.02s`], `13,595/13,595` direct profiles [`11,576` `W=62` relaxation, `1,883` `W=96` normalized, `127` `W=96` M5-split, `9` `W=96` unsplit fallback; `201,851,204` conflicts], and `442/442` tree leaves [`#2559`: `151/151` in `721.06s`; `#144`: `291/291` in `730.55s`], `13,656` total surviving profiles closed for `n12 >= 9`, `0` resumed, `0` undecided, `0` feasible, total wall `5,109.73s`). The complete per-profile and per-leaf JSONL logs (`14,096` records across `step2_profiles_59.jsonl`, `direct_profiles_13595.jsonl`, `hard2_2559_leaves_151.jsonl`, and `hard2_144_leaves_291.jsonl`) are archived as a companion supplement (`mk10-opt192-verification-logs-v1.tar.gz`).
- `paper/mk10_opt192_preprint.tex` — Manuscript detailing all mathematical proofs, filter lemmas, projection soundness, and verification methodology.
- `fjsplib_submission/` — ScheduleOpt / FJSPLib submission summary and byte-identical optimal schedule JSON.
- `requirements.txt` — Pinned stable dependencies (`numpy==2.5.5`, `ortools==9.15.6755`) for `proof_lb192/`.
- `LICENSE` — Explicit Mixed-License assignment covering every file (Parts A–D).
- `SHA256SUMS.txt` — Cryptographic integrity manifest covering every file in this release.

---

## Dependencies & Verified Environment

- **Upper Bound (`UB = 192`):** Python 3 standard library only (zero third-party packages).
- **Lower Bound (`LB = 192`):** Python `>= 3.12, <= 3.14` (`numpy==2.5.5` requires Python `>= 3.12`; stable `ortools==9.15.6755` provides official wheels up to Python `3.14`; see `requirements.txt`).
- **Verified locally on:** macOS arm64 (Apple M4 Max), Python `3.13.18`, `numpy==2.5.5`, stable `ortools==9.15.6755` (module `__version__ == "9.15.6755"`).

---

## Independent Verification Commands

Run all commands from the root directory of this unpacked archive:

### 1. Check File Integrity
```bash
shasum -a 256 -c SHA256SUMS.txt
```

### 2. Verify Upper Bound `UB = 192` (`~2.5 ms` in-process, Stdlib Only)
```bash
python3 -IB schedule/verify_ub192_standalone.py
```

### 3. Run Implementation Self-Test & Independent Hard-2 Structural Audit (`~3 s`)
```bash
python3 -IB proof_lb192/verify_lb192.py --mode self-test
python3 -IB proof_lb192/verify_hard2_trees.py --dry-run
```
- `--mode self-test` provides a positive implementation consistency check (validating the raw left-justified `OPT = 192` schedule **before** normalization, separately validating the normalized schedule, confirming acceptance at `H = 192` under `W = 62` and `W = 97`, rejecting the `OPT = 192` routing profile at `H = 191`, and verifying that CP-SAT is genuinely invoked and proves `INFEASIBLE` on a surviving `H = 191` profile with all loads `<= 191`). General soundness follows from the mathematical proofs in the manuscript.
- `--dry-run` independently reconstructs admissible arcs and per-parent decision sets in stdlib Python from raw `data/mk10.txt` and audits both `mk10_lb192_hard2_tree_manifest.json` and `hard2_canonical_leaves_442.json` (`#2559`: `151` leaves; `#144`: `291` leaves; checking profile indices against the archived constants, while `--mode verify-all` recomputes and checks indices `5,726/2,549` and `5,727/2,550` directly from the freshly enumerated `13,597` survivors). Although `verify_hard2_trees.py` imports OR-Tools at module load time, `--dry-run` verifies structural partition completeness only and executes zero CP-SAT solve calls.

### 4. Full From-Scratch Clean-Room Refutation of `H = 191` (`LB = 192`)
```bash
python3 -IBu proof_lb192/verify_lb192.py --mode verify-all --workers 4 --out-dir verification_logs
```
Adjust `--workers` for your CPU core count. Existing log files in `--out-dir` are never overwritten silently (pass `--overwrite` to replace them, or `--resume` to continue an interrupted run). When resuming, each top-level JSONL record is checked against `mk10_sha256`, `manifest_sha256`, `code_sha256`, horizon, duplicate JSON keys, malformed/truncated JSON, top-level `status == "FEASIBLE"`, and exact profile/pin identity; existing resume logs must end with a trailing newline before appending (nested per-stage `attempts` fields and trailing newlines are not re-audited). Resume logs are trusted local execution state, and official archival reports should always come from a clean uninterrupted run without `--resume`.

**Fixed wall-clock limits & hardware caveat:** `verify-all` uses fixed solver limits: `1.0s` (Step 2) and `0.5s` (Step 3) for the energetic prefilter; `2.5s` for the `W=62` relaxation, `25s` for the initial `W=96` normalized pass, `1,800s` per branch in the `W=96` Lemma 3 `M5`-split pass (up to two branches; observed maximum `1,353.42s` in the M5-split stage, `1,381.42s` total for that profile), and `1,800s` for the unsplit `W=96` fallback (observed maximum `167.90s`); and `900s` per regular tree leaf (`440` leaves, observed maximum `725.91s`) plus `1,800s` for the two root-branch leaves `2559:L0_br1` (`243.01s`) and `144:L0_br1` (`97.58s`). Per-stage counts (`11,576 / 1,883 / 127 / 9`) are therefore run- and hardware-specific, and substantially slower CPUs may abort fail-closed on a time limit without compromising soundness.

---

## Trust Boundary

- **Solver-free claim:** Upper-bound feasibility, precedences, machine non-overlap, and exact makespan (`UB = 192`) are verified directly from raw `data/mk10.txt` and `schedule/mk10_opt192_schedule.json` using only the Python 3 standard library (`schedule/verify_ub192_standalone.py`; the semi-active left-justified property of the schedule holds separately).
- **Zero-solve structural audit:** Hard-2 tree partition completeness (`151` + `291` leaves from raw data and profile bytes) is audited with zero CP-SAT solve calls by `verify_hard2_trees.py --dry-run` (OR-Tools is imported at module load time, while the independent set-based auditor uses only Python stdlib and `build_exact_leaf_tasks` builds the generator's arc set solely for cross-checking).
- **Lower-bound trusted computing base:** The computational proof of `C_max >= 192` trusts:
  1. **Google OR-Tools CP-SAT (`ortools==9.15.6755`)** for Step 1 emptiness (`n12 <= 8`, `525` classes), complete profile enumeration in **both** Step 2 (`144` profiles) and Step 3 (`42,317` profiles with `keep_all_feasible_solutions_in_presolve=True`), and all `INFEASIBLE` refutations; and
  2. **The deterministic/energetic Python prefilters and time-flow model builders** (`proof_lb192/prover_h191.py`, `verify_lb192.py`, `verify_hard2_trees.py`), which prune `85` of `144` profiles in Step 2 and `28,720` of `42,317` profiles in Step 3 before full time-flow solving.
  No externally checkable DRAT/LRAT proof certificates are emitted (so FJSPLib's `certificate` field is `"no"`).

---

## Attribution & Mixed-License Summary (See `LICENSE`)

- **Primal schedule note:** The feasible schedule was obtained using `tightbound.ai`'s proprietary scheduling engine and left-justified. The complete schedule is provided for independent verification against the raw instance. The released verification code can be run without access to the proprietary engine.
- **Part A (MIT License):** `schedule/*`, `fjsplib_submission/*`, `proof_lb192/*.json`, `README.md`, `requirements.txt`, `SHA256SUMS.txt`, `LICENSE`.
- **Part B (Source-Available Non-Commercial Academic Research & Verification License):** `proof_lb192/prover_h191.py`, `proof_lb192/verify_lb192.py`, `proof_lb192/verify_hard2_trees.py` (permitted independent scientific verification, peer review, benchmarking, and non-commercial research—including by employees of commercial organizations—subject to the conditions and commercial-product restrictions in Part B of `LICENSE`).
- **Part C (Manuscript Copyright):** `paper/mk10_opt192_preprint.tex` (copyright held by the author; verbatim unmodified redistribution permitted as part of an unmodified copy/mirror of this complete archive, plus preprint and peer-review distribution; see Part C of `LICENSE`).
- **Part D (Benchmark Data):** `data/mk10.txt` originates from P. Brandimarte (1993) (`DOI: 10.1007/BF02023073`) and is reproduced verbatim in 0-indexed format from `github.com/SchedulingLab/fjsp-instances` under the MIT License (`Copyright (c) 2022 SchedulingLab`).
