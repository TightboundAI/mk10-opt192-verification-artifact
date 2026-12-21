# ScheduleOpt / FJSPLib Submission — `brandimarte/mk10` Closed to Exact Optimality (`OPT = 192`)

**Benchmark:** `Brandimarte / mk10` (`20` jobs, `15` nominal machines [`11` active: `0..9, 12` in 0-based encoding, equivalent to `1..10, 13` in 1-based IDSIA `Mk10.fjs` and ScheduleOpt `mk10.txt`], `240` operations, `716` alternatives, average `2.98` machines/op)  
- 0-based `data/mk10.txt` SHA-256: `9602d49ab54bb8167723c364fcf88e81dfaaa602a01e823b166b3bc749092c9b`  
- 1-based IDSIA `Mk10.fjs` SHA-256: `af2f1b273a881f03b20a45f67e5a1ef4a574bd018f20841f6b468700b50895f1`  
- 1-based ScheduleOpt `mk10.txt` SHA-256: `f926d3522a57571182799de36be8d883f2b9996740a7a05292687edcab6d6d06`

**Previous Best-Known Bounds (as of December 2026):** `LB = 189` (ScheduleOpt FJSPLib) / `LB = 190` (Coupvent des Graviers et al., `arXiv:2504.16106`), `UB = 193`  
**Improved Best-Known Bounds (Verified, Solver-Trusted LB):** **`LB = 192`**, **`UB = 192`**, **`OPT = 192`** (`certificate: "no"` — no external DRAT/LRAT proof certificate emitted; CP-SAT trusted)  
**Author / Affiliation:** Marek Thomas van der Hoeven (ORCID: `0009-0006-0554-9379`) — `tightbound.ai`, The Netherlands (`marek@tightbound.ai`)  
**Verification Artifact (Zenodo DOI):** https://doi.org/10.5281/zenodo.25500611  
**GitHub Repository:** https://github.com/TightboundAI/mk10-opt192-verification-artifact  
**Preprint:** Included in the Zenodo archive (`paper/mk10_opt192_preprint.tex`).

---

## Summary of Evidence

1. **Improved Best-Known Upper Bound (`UB = 192`, Solver-Free Verification):**
   - The feasible schedule was obtained using `tightbound.ai`'s proprietary scheduling engine and left-justified. The complete schedule is provided for independent verification against the raw instance. The released verification code can be run without access to the proprietary engine.
   - Full `240`-operation left-justified integer schedule attached (`mk10_opt192_solution_fjsplib.json`, MIT License, SHA-256 `e9540e460e482dd468f538e78fa061233d5a674e7d294635997525ab373043ce`; 0-based machine IDs, 100% isomorphic to 1-based IDSIA `Mk10.fjs` and ScheduleOpt `mk10.txt` via `machine_id + 1`).
   - Machine loads (`M0..M14`, 0-indexed): `[187, 191, 192, 190, 189, 190, 190, 188, 188, 191, 0, 0, 121, 0, 0]`, `220` precedences, `229` sorted adjacent machine checks covering all `2,677` same-machine pairs, `0` violations, exact makespan **`192`**.
   - Independently verifiable using only the Python 3 standard library (`schedule/verify_ub192_standalone.py`, MIT License, measured `~2.5 ms` in-process on Apple M4 Max / Python `3.13.18`).

2. **Improved Best-Known Lower Bound (`LB = 192`, `H = 191 INFEASIBLE`, Solver-Trusted):**
   - Exhaustive mathematical partition of all `560` routing classes of the unique 13-operation `M12` signature group:
     - `525` classes (`n12 <= 8`): proved jointly `INFEASIBLE` via zero-auxiliary dominated linear profile master (`cp_model_presolve=False`, decisive status `INFEASIBLE`, `0` solutions, `14.31 s`).
     - `25` classes (`n12 in {9, 10}`): `144` raw profiles -> `59` survivors (`37.04 s` enum/filter) -> `59/59` proved `INFEASIBLE` (`17.98 s` refutation; `55.02 s` total).
     - `10` classes (`n12 in {11, 12, 13}`): `42,317` raw profiles -> `22,120` (joint prefix/suffix contention filter) -> `17,552` (profile-induced head/tail filter) -> `13,597` (unary energetic 0-1 prefilter; canonical SHA-256 `31ed08cd2eb5309cfc4f656cb9c2861c4cc10546a32ef24c2033a6b8e61b6d23`) -> `13,595` direct profiles (`11,576` `W=62` relaxation, `1,883` `W=96` normalized, `127` `W=96` M5-split, `9` `W=96` unsplit fallback; `201,851,204` conflicts) + `2` tree-split profiles (`#2559`: `151/151` leaves in `721.06 s`, `14,111,745` conflicts; `#144`: `291/291` leaves in `730.55 s`, `21,527,933` conflicts), all proved `INFEASIBLE` in one uninterrupted `12`-worker run of the frozen release code (`5,109.73 s`, `0` resumed) using stable open-source Google OR-Tools CP-SAT (`ortools==9.15.6755`, Python `3.13.18`, `numpy==2.5.5`). All `14,096` individual per-profile and per-leaf JSONL records are archived in the companion supplement `mk10-opt192-verification-logs-v1.tar.gz`.
   - Trust boundary: The lower-bound proof trusts Google OR-Tools CP-SAT (`ortools==9.15.6755`) for Step 1 emptiness (`n12 <= 8`), complete profile enumeration in **both** Step 2 (`144` profiles) and Step 3 (`42,317` profiles with `keep_all_feasible_solutions_in_presolve=True`), and all `INFEASIBLE` refutations, together with the deterministic/energetic Python prefilters and time-flow model builders in `proof_lb192/*.py`. No external DRAT/LRAT proof certificates are emitted (`certificate: "no"`).
   - Note for CC BY-SA 4.0 benchmark repositories: `mk10_opt192_solution_fjsplib.json` and `verify_ub192_standalone.py` are distributed under the MIT License and may be included alongside CC BY-SA 4.0 benchmark repositories provided their MIT copyright and license notices are retained; the source-available lower-bound scripts (`proof_lb192/*.py`) remain linked externally via the Zenodo/GitHub artifact under Part B of `LICENSE`.

## Suggested `bks.json` Update Snippet (Matching ScheduleOpt Schema)
```json
{
  "instance": "mk10",
  "size": "20 x 15",
  "family": "mk",
  "family_long": "Brandimarte 1993",
  "type": "flexible jobshop",
  "status": "closed",
  "lower_bound": 192,
  "upper_bound": 192,
  "history": {
    "lb": [
      {
        "value": 192,
        "date": "2026-12-21",
        "solver": "tightbound.ai / OR-Tools CP-SAT 9.15.6755",
        "hardware": "Apple M4 Max (12 workers)",
        "time": 5110,
        "certificate": "no"
      },
      {
        "value": 189,
        "date": "2014-01-01",
        "solver": "Quintiq",
        "hardware": null,
        "time": null,
        "certificate": "no"
      }
    ],
    "ub": [
      {
        "value": 192,
        "date": "2026-12-21",
        "solver": "tightbound.ai",
        "hardware": "Apple M4 Max",
        "time": null,
        "certificate": "no"
      },
      {
        "value": 193,
        "date": "2026-01-01",
        "solver": "Quintiq",
        "hardware": null,
        "time": null,
        "certificate": "no"
      }
    ]
  }
}
```
