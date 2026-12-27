import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# CleanroomPPV.Models

Exact real-valued definitions and algebraic identities for the four Positive Predictive Value (PPV)
models in the Ioannidis (2005) vs. Goodman & Greenland (2007) debate:

1. `ppvBase`: Base Bayesian binary-threshold PPV,
   `PPV_0(R, α, β) = ((1 - β) * R) / ((1 - β) * R + α)`.
2. `ppvBias`: Ioannidis (2005) Bias-`u` PPV,
   `PPV_u(R, α, β, u) = ((1 - β) * R + u * β * R) / ((1 - β) * R + α + u * β * R + u * (1 - α))`.
3. `ppvTeams`: Ioannidis (2005) `n`-team competition PPV,
   `PPV_n(R, α, β, n) = ((1 - β^n) * R) / ((1 - β^n) * R + (1 - (1 - α)^n))`.
4. `ppvBF`: Exact-evidence Bayes-factor PPV (Goodman & Greenland 2007),
   `PPV_BF(R, BF) = (R * BF) / (R * BF + 1)`.
-/

namespace CleanroomPPV

/-- Base Bayesian Positive Predictive Value under a binary significance threshold `α` and
Type II error `β` (power `1 - β`), with pre-study odds `R`. -/
noncomputable def ppvBase (R α β : ℝ) : ℝ :=
  ((1 - β) * R) / ((1 - β) * R + α)

/-- Ioannidis (2005) bias-adjusted Positive Predictive Value with bias proportion `u ∈ [0, 1]`. -/
noncomputable def ppvBias (R α β u : ℝ) : ℝ :=
  ((1 - β) * R + u * β * R) / ((1 - β) * R + α + u * β * R + u * (1 - α))

/-- Ioannidis (2005) `n`-team competition Positive Predictive Value when `n` independent teams
test the same relationship and at least one achieves statistical significance. -/
noncomputable def ppvTeams (R α β : ℝ) (n : ℕ) : ℝ :=
  ((1 - β ^ n) * R) / ((1 - β ^ n) * R + (1 - (1 - α) ^ n))

/-- Exact-evidence Bayes-factor Positive Predictive Value (Goodman & Greenland 2007),
conditioning on an observed likelihood ratio / Bayes factor `bf`. -/
noncomputable def ppvBF (R bf : ℝ) : ℝ :=
  (R * bf) / (R * bf + 1)

/-- Effective Bayes factor implied by Ioannidis's bias-`u` model. -/
noncomputable def effectiveBFBias (α β u : ℝ) : ℝ :=
  ((1 - β) + u * β) / (α + u * (1 - α))

/-- Effective Bayes factor implied by Ioannidis's `n`-team competition model. -/
noncomputable def effectiveBFTeams (α β : ℝ) (n : ℕ) : ℝ :=
  (1 - β ^ n) / (1 - (1 - α) ^ n)

/-- Denominator positivity for `ppvBase`. -/
theorem ppvBase_denom_pos {R α β : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : β ≤ 1) :
    0 < (1 - β) * R + α := by
  have h1 : 0 ≤ (1 - β) * R := mul_nonneg (sub_nonneg.mpr hβ) hR
  linarith

/-- Denominator positivity for `ppvBias`. -/
theorem ppvBias_denom_pos {R α β u : ℝ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hu0 : 0 ≤ u) :
    0 < (1 - β) * R + α + u * β * R + u * (1 - α) := by
  have h1 : 0 ≤ (1 - β) * R := mul_nonneg (sub_nonneg.mpr hβ1) hR
  have h2 : 0 ≤ u * β * R := mul_nonneg (mul_nonneg hu0 hβ0) hR
  have h3 : 0 ≤ u * (1 - α) := mul_nonneg hu0 (sub_nonneg.mpr hα1)
  linarith

/-- Denominator positivity for `ppvTeams`. -/
theorem ppvTeams_denom_pos {R α β : ℝ} {n : ℕ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hn : 1 ≤ n) :
    0 < (1 - β ^ n) * R + (1 - (1 - α) ^ n) := by
  have hβpow : β ^ n ≤ 1 := pow_le_one₀ hβ0 hβ1
  have h1 : 0 ≤ (1 - β ^ n) * R := mul_nonneg (sub_nonneg.mpr hβpow) hR
  have hαlt : (1 - α) ^ n < 1 := by
    have hlt : 1 - α < 1 := by linarith
    have hnn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    exact pow_lt_one₀ hnn hlt (by omega)
  linarith

/-- Denominator positivity for `ppvBF`. -/
theorem ppvBF_denom_pos {R bf : ℝ} (hR : 0 ≤ R) (hbf : 0 ≤ bf) :
    0 < R * bf + 1 := by
  have h1 : 0 ≤ R * bf := mul_nonneg hR hbf
  linarith

/-- Zero bias recovers the base Bayesian PPV identically. -/
theorem ppvBias_zero (R α β : ℝ) : ppvBias R α β 0 = ppvBase R α β := by
  unfold ppvBias ppvBase
  ring

/-- Complete bias (`u = 1`) collapses PPV to the pre-study probability `R / (R + 1)`,
completely erasing the evidential value of the study. -/
theorem ppvBias_one (R α β : ℝ) : ppvBias R α β 1 = R / (R + 1) := by
  unfold ppvBias
  congr 1 <;> ring

/-- Single-team competition (`n = 1`) recovers the base Bayesian PPV identically. -/
theorem ppvTeams_one (R α β : ℝ) : ppvTeams R α β 1 = ppvBase R α β := by
  unfold ppvTeams ppvBase
  simp

/-- Base Bayesian PPV is the special case of `ppvBF` with binary-threshold Bayes factor
`(1 - β) / α`. -/
theorem ppvBase_eq_ppvBF {R α β : ℝ} (hα : α ≠ 0) :
    ppvBase R α β = ppvBF R ((1 - β) / α) := by
  unfold ppvBase ppvBF
  field_simp [hα]

/-- Bias-`u` PPV is the special case of `ppvBF` with effective Bayes factor
`((1 - β) + u * β) / (α + u * (1 - α))`. -/
theorem ppvBias_eq_ppvBF {R α β u : ℝ} (hden : α + u * (1 - α) ≠ 0) :
    ppvBias R α β u = ppvBF R (effectiveBFBias α β u) := by
  unfold ppvBias ppvBF effectiveBFBias
  field_simp [hden]
  ring

/-- `n`-team competition PPV is the special case of `ppvBF` with effective Bayes factor
`(1 - β^n) / (1 - (1 - α)^n)`. -/
theorem ppvTeams_eq_ppvBF {R α β : ℝ} {n : ℕ} (hden : 1 - (1 - α) ^ n ≠ 0) :
    ppvTeams R α β n = ppvBF R (effectiveBFTeams α β n) := by
  unfold ppvTeams ppvBF effectiveBFTeams
  field_simp [hden]

end CleanroomPPV
