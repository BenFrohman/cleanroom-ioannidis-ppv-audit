# Clean-Room Replication and Lean 4 Formal Audit: Ioannidis (2005) vs. Goodman & Greenland (2007)

[![Lean CI](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/truth-gate.yml)
[![Python CI](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/python-ci.yml/badge.svg)](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/python-ci.yml)
[![Citation check](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/citation-check.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25735340.svg)](https://doi.org/10.5281/zenodo.25735340)
[![Kernel certificate](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/workflows/kernel-certificate.yml/badge.svg)](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/runs/52432194237)

This repository provides a machine-checked Lean 4 formalization (`leanprover/lean4:v4.26.0`, Mathlib `v4.26.0`, external `lean4checker` replay) and a zero-dependency exact-rational and Monte Carlo Python clean-room replication of the methodological dispute between **Ioannidis (2005)** (*Why Most Published Research Findings Are False*, PLoS Medicine 2(8): e124, DOI `10.1371/journal.pmed.0020124`) and **Goodman & Greenland (2007)** (*Why Most Published Research Findings Are False: Problems in the Analysis*, PLoS Medicine 4(4): e168, DOI `10.1371/journal.pmed.0040168`).

## Scope and Formal Results

All four Positive Predictive Value (PPV) models are formalized over `ℝ` with zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact Necessary & Sufficient `< 1/2` Thresholds** (`CleanroomPPV/Boundaries.lean`):
   - Base binary-threshold model: `PPV_0(R, α, β) < 1/2 ↔ (1 - β)R < α`.
   - Ioannidis bias-`u` model: `PPV_u(R, α, β, u) < 1/2 ↔ (1 - β + uβ)R < α + u(1 - α)`.
   - `n`-team competition model: `PPV_n(R, α, β, n) < 1/2 ↔ (1 - β^n)R < 1 - (1 - α)^n`.
   - Exact-evidence Bayes-factor model: `PPV_BF(R, BF) > 1/2 ↔ R * BF > 1`.
2. **Bias & Competition Degradation**:
   - Whenever power exceeds the false-positive rate (`α < 1 - β`), increasing bias `u` strictly decreases `PPV_u`, and at `u = 1`, `PPV_u = R / (R + 1)`, erasing the test's evidential value.
   - Exact algebraic boundary for when `n`-team competition lowers PPV relative to a single study (`ppvTeams_lt_ppvBase_iff`).
3. **Goodman & Greenland (2007) Resolution Theorems**:
   - **Flip Theorem** (`goodman_greenland_flip`): Whenever `R > 0` and `PPV_0 < 1/2`, any exact observed Bayes factor `BF > 1/R` yields `PPV_BF > 1/2`.
   - **Evidential-Cap Theorem** (`goodman_greenland_bias_cap`): For every `u ∈ (0, 1)`, Ioannidis's bias-`u` effective Bayes factor is strictly bounded above by `1/u`.
4. **Exact Rational Certification of Ioannidis (2005) Table 4** (`CleanroomPPV/Table4Cert.lean`):
   - All 9 canonical scenarios are proved equal to their exact reduced rationals (`164/193`, `386/453`, `88/217`, `3/13`, `28/163`, `86/421`, `44/379`, `7/6757`, `3/2003`), matching every published rounded display value in Ioannidis (2005) Table 4, with Rows 1–2 exceeding `1/2` and Rows 3–9 strictly below `1/2`.

## Repository Layout

```text
.
├── CleanroomPPV.lean                 # Root Lean 4 library module
├── CleanroomPPV/
│   ├── Models.lean                   # Exact PPV_0, PPV_u, PPV_n, PPV_BF definitions & identities
│   ├── Boundaries.lean               # Thresholds, monotonicity, bias/competition & Goodman-Greenland theorems
│   ├── Table4Cert.lean               # Exact rational Lean 4 proofs of all 9 Ioannidis Table 4 rows
│   ├── Semantics.lean                # Truth Gate lock (formal_claim <-> paper_claim)
│   └── VerifyAxioms.lean             # #print axioms audit across all 45 public theorems
├── python/
│   ├── cleanroom_ppv.py              # Zero-dependency exact-rational, 80-digit Decimal, Monte Carlo & grid CLI
│   └── test_cleanroom_ppv.py         # Unit and clean-room convergence test suite
├── examples/
│   └── table4_scenarios.json         # Machine-readable Ioannidis (2005) Table 4 scenarios
├── paper/
│   ├── main.tex                      # LaTeX preprint (SHA-256 locked in truth-gate.lock.json)
│   ├── main.pdf                      # Compiled 3-page preprint PDF
│   └── references.bib                # Verified BibTeX bibliography (11 scholarly works)
├── scripts/
│   ├── verify-lock.sh                # End-to-end Truth Gate + build + axiom verification
│   ├── verify_truth_gate.py          # Lock, source scan, wording gate, and axiom log verifier
│   └── citation_check.py             # CITATION.cff and bibliography density checker
├── skills/cleanroom-ppv-audit/
│   └── SKILL.md                      # Drop-in agent skill for running the audit
├── truth-gate.lock.json              # Locked SHA-256 hashes of claims, paper, and toolchain
├── TRUTH_GATE.md                     # Semantics lock specification
├── CITATION.cff                      # CFF 1.2.0 citation metadata
├── LICENSE                           # Apache-2.0
├── NOTICE                            # Copyright & ORCID notice
├── AUTHORS.md                        # Sole author record
└── SECURITY.md                       # Security & soundness reporting policy
```

## Quickstart & Verification

### Lean 4 Kernel Build, Axiom Audit, and `lean4checker` Replay
```bash
lake exe cache get
bash scripts/verify-lock.sh
for mod in CleanroomPPV.Models CleanroomPPV.Boundaries CleanroomPPV.Table4Cert CleanroomPPV.Semantics CleanroomPPV.VerifyAxioms CleanroomPPV; do
  lake exe lean4checker "$mod"
done
```

### Clean-Room Python Replication & Tests
```bash
python3 python/cleanroom_ppv.py --table4 --monte-carlo --sensitivity
PYTHONPATH=python python3 -m unittest discover -s python -p 'test_*.py' -v
```

## Citation

Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff).

- **Author:** Benjamin Stanley Frohman (ORCID: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718))
- **Zenodo DOI:** [10.5281/zenodo.25735340](https://doi.org/10.5281/zenodo.25735340) (version 1.0.1, December 28, 2026; record [https://zenodo.org/records/25735340](https://zenodo.org/records/25735340)). Concept DOI: [10.5281/zenodo.25689908](https://doi.org/10.5281/zenodo.25689908).
- **Machine-checked kernel certificate:** [GitHub Actions run 52432194237](https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit/actions/runs/52432194237), artifact `kernel-certificate`, on commit `a2dbd66493cb072fe267f7e9c5f5252194f4520b`: 50 theorems, 0 `sorry`, axioms within `propext`, `Classical.choice`, `Quot.sound`, stock `lean4checker` replay, replay-coverage gate 6 of 6 source modules replayed (PASS).

```bibtex
@software{frohman2026cleanroom_ioannidis_ppv,
  author  = {Frohman, Benjamin Stanley},
  title   = {Clean-Room Replication and Lean 4 Formal Audit of the Ioannidis (2005) vs. Goodman & Greenland (2007) Positive Predictive Value Dispute},
  year    = {2026},
  version = {1.0.1},
  url     = {https://github.com/BenFrohman/cleanroom-ioannidis-ppv-audit},
  doi     = {10.5281/zenodo.25735340},
  note    = {Concept DOI: 10.5281/zenodo.25689908}
}
```
