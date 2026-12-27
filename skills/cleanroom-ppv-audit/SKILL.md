---
name: cleanroom-ppv-audit
description: Run the clean-room exact-rational, 80-digit decimal, and Monte Carlo Positive Predictive Value (PPV) audit for Ioannidis (2005) and Goodman & Greenland (2007), and verify the Lean 4 formal proofs and Truth Gate.
---

# Clean-Room PPV Audit Skill

Use this skill to reproduce the exact-rational tables, Monte Carlo convergence checks, Goodman & Greenland sensitivity grid, and Lean 4 kernel proofs in `BenFrohman/cleanroom-ioannidis-ppv-audit`.

## Commands

### 1. Run Exact-Rational Table 4 Replication & Sensitivity Grid
```bash
python3 python/cleanroom_ppv.py --table4 --sensitivity
```

### 2. Run Deterministic Monte Carlo Audit (N = 200,000 per scenario)
```bash
python3 python/cleanroom_ppv.py --monte-carlo --n-studies 200000 --seed 20261227
```

### 3. Run Python Unit Test Suite
```bash
PYTHONPATH=python python3 -m unittest discover -s python -p 'test_*.py' -v
```

### 4. Verify Lean 4 Build, Standard Axioms, Truth Gate, and lean4checker Replay
```bash
bash scripts/verify-lock.sh
for mod in CleanroomPPV.Models CleanroomPPV.Boundaries CleanroomPPV.Table4Cert CleanroomPPV.Semantics CleanroomPPV.VerifyAxioms CleanroomPPV; do
  lake exe lean4checker "$mod"
done
```
