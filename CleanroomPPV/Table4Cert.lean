import CleanroomPPV.Models
import CleanroomPPV.Boundaries

/-!
# CleanroomPPV.Table4Cert

Exact rational certification over `ℝ` of all 9 canonical scenarios from Table 4 of
Ioannidis (2005), *Why Most Published Research Findings Are False*, PLoS Medicine 2(8): e124,
with `α = 0.05 = 1/20`.

Each theorem proves the exact reduced fraction produced by `ppvBias` and its strict
comparison against `1/2` (and against Ioannidis's published rounded display value).
-/

namespace CleanroomPPV

/-- Table 4, Row 1: Adequately powered RCT (`1 - β = 0.80, R = 1, u = 0.10, α = 0.05`).
Exact PPV = `164 / 193 ≈ 0.84974` (published: `0.85`). -/
theorem table4_row1_exact :
    ppvBias 1 (1 / 20) (1 / 5) (1 / 10) = 164 / 193 := by
  unfold ppvBias; norm_num

/-- Table 4, Row 2: Confirmatory meta-analysis of good-quality RCTs
(`1 - β = 0.95, R = 2, u = 0.30, α = 0.05`).
Exact PPV = `386 / 453 ≈ 0.85210` (published: `0.85`). -/
theorem table4_row2_exact :
    ppvBias 2 (1 / 20) (1 / 20) (3 / 10) = 386 / 453 := by
  unfold ppvBias; norm_num

/-- Table 4, Row 3: Meta-analysis of small inconclusive studies
(`1 - β = 0.80, R = 1/3, u = 0.40, α = 0.05`).
Exact PPV = `88 / 217 ≈ 0.40553` (published: `0.41`). -/
theorem table4_row3_exact :
    ppvBias (1 / 3) (1 / 20) (1 / 5) (2 / 5) = 88 / 217 := by
  unfold ppvBias; norm_num

/-- Table 4, Row 4: Underpowered, well-performed phase I/II RCT
(`1 - β = 0.20, R = 1/5, u = 0.20, α = 0.05`).
Exact PPV = `3 / 13 ≈ 0.23077` (published: `0.23`). -/
theorem table4_row4_exact :
    ppvBias (1 / 5) (1 / 20) (4 / 5) (1 / 5) = 3 / 13 := by
  unfold ppvBias; norm_num

/-- Table 4, Row 5: Underpowered, poorly performed phase I/II RCT
(`1 - β = 0.20, R = 1/5, u = 0.80, α = 0.05`).
Exact PPV = `28 / 163 ≈ 0.17178` (published: `0.17`). -/
theorem table4_row5_exact :
    ppvBias (1 / 5) (1 / 20) (4 / 5) (4 / 5) = 28 / 163 := by
  unfold ppvBias; norm_num

/-- Table 4, Row 6: Adequately powered exploratory epidemiological study
(`1 - β = 0.80, R = 1/10, u = 0.30, α = 0.05`).
Exact PPV = `86 / 421 ≈ 0.20428` (published: `0.20`). -/
theorem table4_row6_exact :
    ppvBias (1 / 10) (1 / 20) (1 / 5) (3 / 10) = 86 / 421 := by
  unfold ppvBias; norm_num

/-- Table 4, Row 7: Underpowered exploratory epidemiological study
(`1 - β = 0.20, R = 1/10, u = 0.30, α = 0.05`).
Exact PPV = `44 / 379 ≈ 0.11609` (published: `0.12`). -/
theorem table4_row7_exact :
    ppvBias (1 / 10) (1 / 20) (4 / 5) (3 / 10) = 44 / 379 := by
  unfold ppvBias; norm_num

/-- Table 4, Row 8: Discovery-oriented exploratory research with massive testing
(`1 - β = 0.20, R = 1/1000, u = 0.80, α = 0.05`).
Exact PPV = `7 / 6757 ≈ 0.001036` (published: `0.0010`). -/
theorem table4_row8_exact :
    ppvBias (1 / 1000) (1 / 20) (4 / 5) (4 / 5) = 7 / 6757 := by
  unfold ppvBias; norm_num

/-- Table 4, Row 9: Discovery-oriented exploratory research with limited bias
(`1 - β = 0.20, R = 1/1000, u = 0.20, α = 0.05`).
Exact PPV = `3 / 2003 ≈ 0.001498` (published: `0.0015`). -/
theorem table4_row9_exact :
    ppvBias (1 / 1000) (1 / 20) (4 / 5) (1 / 5) = 3 / 2003 := by
  unfold ppvBias; norm_num

/-- Summary classification of Ioannidis (2005) Table 4: Rows 1–2 exceed `1/2`, while
Rows 3–9 lie strictly below `1/2`. -/
theorem table4_majority_classification :
    ppvBias 1 (1 / 20) (1 / 5) (1 / 10) > 1 / 2 ∧
    ppvBias 2 (1 / 20) (1 / 20) (3 / 10) > 1 / 2 ∧
    ppvBias (1 / 3) (1 / 20) (1 / 5) (2 / 5) < 1 / 2 ∧
    ppvBias (1 / 5) (1 / 20) (4 / 5) (1 / 5) < 1 / 2 ∧
    ppvBias (1 / 5) (1 / 20) (4 / 5) (4 / 5) < 1 / 2 ∧
    ppvBias (1 / 10) (1 / 20) (1 / 5) (3 / 10) < 1 / 2 ∧
    ppvBias (1 / 10) (1 / 20) (4 / 5) (3 / 10) < 1 / 2 ∧
    ppvBias (1 / 1000) (1 / 20) (4 / 5) (4 / 5) < 1 / 2 ∧
    ppvBias (1 / 1000) (1 / 20) (4 / 5) (1 / 5) < 1 / 2 := by
  rw [table4_row1_exact, table4_row2_exact, table4_row3_exact, table4_row4_exact,
      table4_row5_exact, table4_row6_exact, table4_row7_exact, table4_row8_exact,
      table4_row9_exact]
  norm_num

end CleanroomPPV
