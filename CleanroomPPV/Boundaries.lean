import CleanroomPPV.Models

/-!
# CleanroomPPV.Boundaries

Formal proofs of range bounds, exact necessary-and-sufficient "most findings are false" (`< 1/2`)
and "more likely true than false" (`> 1/2`) boundaries, strict monotonicity, bias degradation,
competition degradation, and the Goodman & Greenland (2007) Flip and Evidential-Cap theorems.
-/

namespace CleanroomPPV

/-! ### Range bounds -/

/-- Base PPV lies in `[0, 1]`. -/
theorem ppvBase_mem_Icc {R α β : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : β ≤ 1) :
    0 ≤ ppvBase R α β ∧ ppvBase R α β ≤ 1 := by
  unfold ppvBase
  have hd : 0 < (1 - β) * R + α := ppvBase_denom_pos hR hα hβ
  have hnum : 0 ≤ (1 - β) * R := mul_nonneg (sub_nonneg.mpr hβ) hR
  constructor
  · exact div_nonneg hnum hd.le
  · rw [div_le_one hd]
    linarith

/-- Base PPV lies strictly in `(0, 1)` under interior parameters. -/
theorem ppvBase_mem_Ioo {R α β : ℝ} (hR : 0 < R) (hα : 0 < α) (hβ : β < 1) :
    0 < ppvBase R α β ∧ ppvBase R α β < 1 := by
  unfold ppvBase
  have hd : 0 < (1 - β) * R + α := ppvBase_denom_pos hR.le hα hβ.le
  have hnum : 0 < (1 - β) * R := mul_pos (sub_pos.mpr hβ) hR
  constructor
  · exact div_pos hnum hd
  · rw [div_lt_one hd]
    linarith

/-- Bias-adjusted PPV lies in `[0, 1]`. -/
theorem ppvBias_mem_Icc {R α β u : ℝ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hu0 : 0 ≤ u) :
    0 ≤ ppvBias R α β u ∧ ppvBias R α β u ≤ 1 := by
  unfold ppvBias
  have hd : 0 < (1 - β) * R + α + u * β * R + u * (1 - α) :=
    ppvBias_denom_pos hR hα0 hα1 hβ0 hβ1 hu0
  have hnum : 0 ≤ (1 - β) * R + u * β * R := by
    have h1 : 0 ≤ (1 - β) * R := mul_nonneg (sub_nonneg.mpr hβ1) hR
    have h2 : 0 ≤ u * β * R := mul_nonneg (mul_nonneg hu0 hβ0) hR
    linarith
  have hfa : 0 ≤ α + u * (1 - α) := by
    have h3 : 0 ≤ u * (1 - α) := mul_nonneg hu0 (sub_nonneg.mpr hα1)
    linarith
  constructor
  · exact div_nonneg hnum hd.le
  · rw [div_le_one hd]
    linarith

/-- `n`-team competition PPV lies in `[0, 1]`. -/
theorem ppvTeams_mem_Icc {R α β : ℝ} {n : ℕ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hn : 1 ≤ n) :
    0 ≤ ppvTeams R α β n ∧ ppvTeams R α β n ≤ 1 := by
  unfold ppvTeams
  have hd : 0 < (1 - β ^ n) * R + (1 - (1 - α) ^ n) :=
    ppvTeams_denom_pos hR hα0 hα1 hβ0 hβ1 hn
  have hβpow : β ^ n ≤ 1 := pow_le_one₀ hβ0 hβ1
  have hnum : 0 ≤ (1 - β ^ n) * R := mul_nonneg (sub_nonneg.mpr hβpow) hR
  have hαlt : (1 - α) ^ n < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hα1) (by linarith) (by omega)
  constructor
  · exact div_nonneg hnum hd.le
  · rw [div_le_one hd]
    linarith

/-- Exact-evidence Bayes-factor PPV lies strictly in `(0, 1)` for positive `R, bf`. -/
theorem ppvBF_mem_Ioo {R bf : ℝ} (hR : 0 < R) (hbf : 0 < bf) :
    0 < ppvBF R bf ∧ ppvBF R bf < 1 := by
  unfold ppvBF
  have hd : 0 < R * bf + 1 := ppvBF_denom_pos hR.le hbf.le
  have hnum : 0 < R * bf := mul_pos hR hbf
  constructor
  · exact div_pos hnum hd
  · rw [div_lt_one hd]
    linarith

/-! ### Exact Necessary & Sufficient "Most Findings Are False" (`< 1/2`) Thresholds -/

/-- Base model threshold: `PPV_0 < 1/2 ↔ (1 - β) * R < α`. -/
theorem ppvBase_lt_half_iff {R α β : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : β ≤ 1) :
    ppvBase R α β < 1 / 2 ↔ (1 - β) * R < α := by
  unfold ppvBase
  have hd : 0 < (1 - β) * R + α := ppvBase_denom_pos hR hα hβ
  rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- Base model threshold: `PPV_0 > 1/2 ↔ (1 - β) * R > α`. -/
theorem ppvBase_gt_half_iff {R α β : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : β ≤ 1) :
    ppvBase R α β > 1 / 2 ↔ (1 - β) * R > α := by
  unfold ppvBase
  have hd : 0 < (1 - β) * R + α := ppvBase_denom_pos hR hα hβ
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd]
  constructor <;> intro h <;> linarith

/-- Bias-`u` model threshold: `PPV_u < 1/2 ↔ (1 - β + u * β) * R < α + u * (1 - α)`. -/
theorem ppvBias_lt_half_iff {R α β u : ℝ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hu0 : 0 ≤ u) :
    ppvBias R α β u < 1 / 2 ↔ (1 - β + u * β) * R < α + u * (1 - α) := by
  unfold ppvBias
  have hd : 0 < (1 - β) * R + α + u * β * R + u * (1 - α) :=
    ppvBias_denom_pos hR hα0 hα1 hβ0 hβ1 hu0
  rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- Bias-`u` model threshold: `PPV_u > 1/2 ↔ (1 - β + u * β) * R > α + u * (1 - α)`. -/
theorem ppvBias_gt_half_iff {R α β u : ℝ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hu0 : 0 ≤ u) :
    ppvBias R α β u > 1 / 2 ↔ (1 - β + u * β) * R > α + u * (1 - α) := by
  unfold ppvBias
  have hd : 0 < (1 - β) * R + α + u * β * R + u * (1 - α) :=
    ppvBias_denom_pos hR hα0 hα1 hβ0 hβ1 hu0
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd]
  constructor <;> intro h <;> linarith

/-- `n`-team competition threshold: `PPV_n < 1/2 ↔ (1 - β^n) * R < 1 - (1 - α)^n`. -/
theorem ppvTeams_lt_half_iff {R α β : ℝ} {n : ℕ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hn : 1 ≤ n) :
    ppvTeams R α β n < 1 / 2 ↔ (1 - β ^ n) * R < 1 - (1 - α) ^ n := by
  unfold ppvTeams
  have hd : 0 < (1 - β ^ n) * R + (1 - (1 - α) ^ n) :=
    ppvTeams_denom_pos hR hα0 hα1 hβ0 hβ1 hn
  rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- `n`-team competition threshold: `PPV_n > 1/2 ↔ (1 - β^n) * R > 1 - (1 - α)^n`. -/
theorem ppvTeams_gt_half_iff {R α β : ℝ} {n : ℕ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hn : 1 ≤ n) :
    ppvTeams R α β n > 1 / 2 ↔ (1 - β ^ n) * R > 1 - (1 - α) ^ n := by
  unfold ppvTeams
  have hd : 0 < (1 - β ^ n) * R + (1 - (1 - α) ^ n) :=
    ppvTeams_denom_pos hR hα0 hα1 hβ0 hβ1 hn
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd]
  constructor <;> intro h <;> linarith

/-- Exact-evidence Bayes-factor threshold: `PPV_BF > 1/2 ↔ R * bf > 1`. -/
theorem ppvBF_gt_half_iff {R bf : ℝ} (hR : 0 ≤ R) (hbf : 0 ≤ bf) :
    ppvBF R bf > 1 / 2 ↔ R * bf > 1 := by
  unfold ppvBF
  have hd : 0 < R * bf + 1 := ppvBF_denom_pos hR hbf
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd]
  constructor <;> intro h <;> linarith

/-- Exact-evidence Bayes-factor threshold: `PPV_BF < 1/2 ↔ R * bf < 1`. -/
theorem ppvBF_lt_half_iff {R bf : ℝ} (hR : 0 ≤ R) (hbf : 0 ≤ bf) :
    ppvBF R bf < 1 / 2 ↔ R * bf < 1 := by
  unfold ppvBF
  have hd : 0 < R * bf + 1 := ppvBF_denom_pos hR hbf
  rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-! ### Monotonicity & Ioannidis Corollaries -/

/-- Increasing pre-study odds `R` strictly increases `ppvBase`. -/
theorem ppvBase_strictMono_R {R₁ R₂ α β : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) (hα : 0 < α) (hβ : β < 1) :
    ppvBase R₁ α β < ppvBase R₂ α β := by
  unfold ppvBase
  have hd1 : 0 < (1 - β) * R₁ + α := ppvBase_denom_pos hR₁ hα hβ.le
  have hd2 : 0 < (1 - β) * R₂ + α := ppvBase_denom_pos (by linarith) hα hβ.le
  rw [div_lt_div_iff₀ hd1 hd2]
  have h1 : 0 < (1 - β) * α * (R₂ - R₁) := mul_pos (mul_pos (sub_pos.mpr hβ) hα) (sub_pos.mpr hR)
  nlinarith

/-- Decreasing Type II error `β` (i.e. increasing power `1 - β`) strictly increases `ppvBase`. -/
theorem ppvBase_strictAnti_beta {R α β₁ β₂ : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : β₁ < β₂) (hβ₂ : β₂ ≤ 1) :
    ppvBase R α β₂ < ppvBase R α β₁ := by
  unfold ppvBase
  have hd1 : 0 < (1 - β₁) * R + α := ppvBase_denom_pos hR.le hα (by linarith)
  have hd2 : 0 < (1 - β₂) * R + α := ppvBase_denom_pos hR.le hα hβ₂
  rw [div_lt_div_iff₀ hd2 hd1]
  have h1 : 0 < R * α * (β₂ - β₁) := mul_pos (mul_pos hR hα) (sub_pos.mpr hβ)
  nlinarith

/-- Increasing Type I error `α` strictly decreases `ppvBase`. -/
theorem ppvBase_strictAnti_alpha {R α₁ α₂ β : ℝ}
    (hR : 0 < R) (hα₁ : 0 < α₁) (hα : α₁ < α₂) (hβ : β < 1) :
    ppvBase R α₂ β < ppvBase R α₁ β := by
  unfold ppvBase
  have hd1 : 0 < (1 - β) * R + α₁ := ppvBase_denom_pos hR.le hα₁ hβ.le
  have hd2 : 0 < (1 - β) * R + α₂ := ppvBase_denom_pos hR.le (by linarith) hβ.le
  rw [div_lt_div_iff₀ hd2 hd1]
  have h1 : 0 < (1 - β) * R * (α₂ - α₁) := mul_pos (mul_pos (sub_pos.mpr hβ) hR) (sub_pos.mpr hα)
  nlinarith

/-- Increasing the observed Bayes factor strictly increases `ppvBF`. -/
theorem ppvBF_strictMono_bf {R bf₁ bf₂ : ℝ}
    (hR : 0 < R) (hbf₁ : 0 ≤ bf₁) (hbf : bf₁ < bf₂) :
    ppvBF R bf₁ < ppvBF R bf₂ := by
  unfold ppvBF
  have hd1 : 0 < R * bf₁ + 1 := ppvBF_denom_pos hR.le hbf₁
  have hd2 : 0 < R * bf₂ + 1 := ppvBF_denom_pos hR.le (by linarith)
  rw [div_lt_div_iff₀ hd1 hd2]
  have h1 : 0 < R * (bf₂ - bf₁) := mul_pos hR (sub_pos.mpr hbf)
  nlinarith

/-- **Bias Degradation Theorem**: Whenever a study's power exceeds its false-positive rate
(`α < 1 - β`), increasing bias `u` strictly decreases `ppvBias`. -/
theorem ppvBias_strictAnti_u {R α β u₁ u₂ : ℝ}
    (hR : 0 < R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hpow : α < 1 - β) (hu₁ : 0 ≤ u₁) (hu : u₁ < u₂) :
    ppvBias R α β u₂ < ppvBias R α β u₁ := by
  unfold ppvBias
  have hd1 : 0 < (1 - β) * R + α + u₁ * β * R + u₁ * (1 - α) :=
    ppvBias_denom_pos hR.le hα0 hα1 hβ0 hβ1 hu₁
  have hd2 : 0 < (1 - β) * R + α + u₂ * β * R + u₂ * (1 - α) :=
    ppvBias_denom_pos hR.le hα0 hα1 hβ0 hβ1 (by linarith)
  rw [div_lt_div_iff₀ hd2 hd1]
  have hpos : 0 < R * (1 - β - α) * (u₂ - u₁) :=
    mul_pos (mul_pos hR (by linarith)) (sub_pos.mpr hu)
  have hident :
      ((1 - β) * R + u₁ * β * R) * ((1 - β) * R + α + u₂ * β * R + u₂ * (1 - α)) -
      ((1 - β) * R + u₂ * β * R) * ((1 - β) * R + α + u₁ * β * R + u₁ * (1 - α)) =
      R * (1 - β - α) * (u₂ - u₁) := by
    ring
  linarith

/-- Under `α ≤ 1 - β` and `0 ≤ u`, bias never increases PPV above the unbiased baseline. -/
theorem ppvBias_le_ppvBase {R α β u : ℝ}
    (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hpow : α ≤ 1 - β) (hu0 : 0 ≤ u) :
    ppvBias R α β u ≤ ppvBase R α β := by
  rw [← ppvBias_zero R α β]
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · exact le_rfl
  · rcases eq_or_lt_of_le hR with rfl | hR_pos
    · unfold ppvBias; simp
    · rcases eq_or_lt_of_le hpow with hpow_eq | hpow_lt
      · unfold ppvBias
        have hd0 : 0 < (1 - β) * R + α + 0 * β * R + 0 * (1 - α) :=
          ppvBias_denom_pos hR_pos.le hα0 hα1 hβ0 hβ1 le_rfl
        have hdu : 0 < (1 - β) * R + α + u * β * R + u * (1 - α) :=
          ppvBias_denom_pos hR_pos.le hα0 hα1 hβ0 hβ1 hu_pos.le
        rw [div_le_div_iff₀ hdu hd0]
        have : α = 1 - β := hpow_eq
        subst this
        nlinarith
      · exact (ppvBias_strictAnti_u hR_pos hα0 hα1 hβ0 hβ1 hpow_lt le_rfl hu_pos).le

/-- **Competition Degradation Boundary**: Exact algebraic necessary and sufficient condition
under which `n`-team competition strictly lowers PPV relative to a single study. -/
theorem ppvTeams_lt_ppvBase_iff {R α β : ℝ} {n : ℕ}
    (hR : 0 < R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hn : 1 ≤ n) :
    ppvTeams R α β n < ppvBase R α β ↔
      (1 - β ^ n) * α < (1 - β) * (1 - (1 - α) ^ n) := by
  unfold ppvTeams ppvBase
  have hd_n : 0 < (1 - β ^ n) * R + (1 - (1 - α) ^ n) :=
    ppvTeams_denom_pos hR.le hα0 hα1 hβ0 hβ1 hn
  have hd_0 : 0 < (1 - β) * R + α := ppvBase_denom_pos hR.le hα0 hβ1
  rw [div_lt_div_iff₀ hd_n hd_0]
  have hdiff :
      ((1 - β) * R) * ((1 - β ^ n) * R + (1 - (1 - α) ^ n)) -
      ((1 - β ^ n) * R) * ((1 - β) * R + α) =
      R * ((1 - β) * (1 - (1 - α) ^ n) - (1 - β ^ n) * α) := by
    ring
  constructor
  · intro h
    have hprod : 0 < R * ((1 - β) * (1 - (1 - α) ^ n) - (1 - β ^ n) * α) := by linarith
    have hpos : 0 < (1 - β) * (1 - (1 - α) ^ n) - (1 - β ^ n) * α :=
      (mul_pos_iff_of_pos_left hR).mp hprod
    linarith
  · intro h
    have hprod : 0 < R * ((1 - β) * (1 - (1 - α) ^ n) - (1 - β ^ n) * α) :=
      mul_pos hR (by linarith)
    linarith

/-! ### Goodman & Greenland (2007) Resolution Theorems -/

/-- **Goodman–Greenland Flip Theorem**: For any prior odds `R > 0` and any binary-threshold
regime where `PPV_0(R, α, β) < 1/2`, whenever an exact observed Bayes factor satisfies
`bf > 1 / R`, the exact-evidence posterior satisfies `PPV_BF(R, bf) > 1/2` (and strictly
exceeds `PPV_0(R, α, β)`). This proves mathematically why conditioning on the observed
likelihood ratio can reverse Ioannidis's binary-threshold verdict without contradicting his
algebra. -/
theorem goodman_greenland_flip {R α β bf : ℝ}
    (hR : 0 < R)
    (hlow : ppvBase R α β < 1 / 2) (hbf : 1 / R < bf) :
    ppvBF R bf > 1 / 2 ∧ ppvBase R α β < ppvBF R bf := by
  have hbf_pos : 0 < bf := lt_trans (div_pos one_pos hR) hbf
  have hRbf : 1 < R * bf := by
    have h := (div_lt_iff₀ hR).mp hbf
    linarith
  have hgt : ppvBF R bf > 1 / 2 := (ppvBF_gt_half_iff hR.le hbf_pos.le).mpr hRbf
  exact ⟨hgt, lt_trans hlow hgt⟩

/-- **Goodman–Greenland Evidential-Cap Theorem**: In Ioannidis's bias-`u` model with `u > 0`,
the effective Bayes factor `effectiveBFBias α β u` is bounded above by `1 / u` (and strictly
less than `1 / u` whenever `α > 0` and `u < 1`). Thus large `u` caps the evidential strength
of any study at `1 / u` regardless of the observed data. -/
theorem goodman_greenland_bias_cap {α β u : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hu0 : 0 < u) (hu1 : u < 1) :
    effectiveBFBias α β u < 1 / u := by
  unfold effectiveBFBias
  have hden : 0 < α + u * (1 - α) := by
    have h1 : 0 ≤ u * (1 - α) := mul_nonneg hu0.le (sub_nonneg.mpr hα1)
    linarith
  rw [div_lt_div_iff₀ hden hu0]
  have h1 : 0 < (1 - u) * α := mul_pos (sub_pos.mpr hu1) hα0
  have h2 : 0 ≤ u * (1 - u) * β := mul_nonneg (mul_nonneg hu0.le (sub_nonneg.mpr hu1.le)) hβ0
  nlinarith

end CleanroomPPV
