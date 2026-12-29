# Truth Gate (Semantics Lock)

This repository enforces a mandatory Lean 4 Semantics Lock (`CleanroomPPV/Semantics.lean`) verified by `scripts/verify-lock.sh` and `.github/workflows/truth-gate.yml`.

## What Is Locked
- `CleanroomPPV.formal_claim` bundles the formal theorems proved across `Models.lean`, `Boundaries.lean`, and `Table4Cert.lean`.
- `CleanroomPPV.paper_claim` is an independent, literal Lean 4 transcription of the verbatim English claim in Section 2 of `paper/main.tex` (SHA-256: `3feb378eca91b7dbefafe3dff59bb41939401cfbd7c6177ff032a9c6bf60c116`), written directly from the explicit rational formulas without referencing `formal_claim`.
- `CleanroomPPV.intended_correspondence : formal_claim ↔ paper_claim` proves equivalence by explicit componentwise unfolding (never `Iff.rfl` or `rfl`).
- `CleanroomPPV.paper_claim_proved : paper_claim` transports the machine-checked proof across `intended_correspondence`.

## Verification Command
```bash
bash scripts/verify-lock.sh
```

All 45 audited theorems depend strictly on the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and all 6 Lean modules pass external `lean4checker` kernel replay.
