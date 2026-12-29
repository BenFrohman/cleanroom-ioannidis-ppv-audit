import CleanroomPPV.Models
import CleanroomPPV.Boundaries
import CleanroomPPV.Table4Cert

/-!
# CleanroomPPV.Semantics

Truth Gate semantics lock for `BenFrohman/cleanroom-ioannidis-ppv-audit`.
Paper path: `paper/main.tex`
Paper SHA-256: `08db1ffe01665863dd476515872f1ad8e99a98dbea5f01891d0e8003835b8014`
Section: Section 2 (Locked Formal Claim and Lean 4 Audit)

`formal_claim` packages the library-level formal theorems using the named definitions
(`ppvBase`, `ppvBias`, `ppvTeams`, `ppvBF`, `effectiveBFBias`).
`paper_claim` is an independent, literal Lean transcription of the verbatim English claim
in Section 2 of `paper/main.tex`, written directly from the rational formulas without
referencing `formal_claim`. `intended_correspondence` proves `formal_claim ↔ paper_claim`
by explicit algebraic unfolding and logical equivalence (never `Iff.rfl` or `rfl`).
-/

namespace CleanroomPPV

/-- Formal development claim bundling the core theorems proved across `Models`, `Boundaries`,
and `Table4Cert`. -/
def formal_claim : Prop :=
  (∀ R α β : ℝ, 0 ≤ R → 0 < α → β ≤ 1 → (ppvBase R α β < 1 / 2 ↔ (1 - β) * R < α)) ∧
  (∀ R α β u : ℝ, 0 ≤ R → 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 → 0 ≤ u →
    (ppvBias R α β u < 1 / 2 ↔ (1 - β + u * β) * R < α + u * (1 - α))) ∧
  (∀ (R α β : ℝ) (n : ℕ), 0 ≤ R → 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 → 1 ≤ n →
    (ppvTeams R α β n < 1 / 2 ↔ (1 - β ^ n) * R < 1 - (1 - α) ^ n)) ∧
  (∀ R bf : ℝ, 0 ≤ R → 0 ≤ bf → (ppvBF R bf > 1 / 2 ↔ R * bf > 1)) ∧
  (∀ R α β u₁ u₂ : ℝ, 0 < R → 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 → α < 1 - β → 0 ≤ u₁ → u₁ < u₂ →
    ppvBias R α β u₂ < ppvBias R α β u₁) ∧
  (∀ R α β : ℝ, ppvBias R α β 1 = R / (R + 1)) ∧
  (∀ α β u : ℝ, 0 < α → α ≤ 1 → 0 ≤ β → 0 < u → u < 1 → effectiveBFBias α β u < 1 / u) ∧
  (∀ R α β bf : ℝ, 0 < R → ppvBase R α β < 1 / 2 → 1 / R < bf → ppvBF R bf > 1 / 2) ∧
  (ppvBias 1 (1 / 20) (1 / 5) (1 / 10) = 164 / 193 ∧
   ppvBias 2 (1 / 20) (1 / 20) (3 / 10) = 386 / 453 ∧
   ppvBias (1 / 3) (1 / 20) (1 / 5) (2 / 5) = 88 / 217 ∧
   ppvBias (1 / 5) (1 / 20) (4 / 5) (1 / 5) = 3 / 13 ∧
   ppvBias (1 / 5) (1 / 20) (4 / 5) (4 / 5) = 28 / 163 ∧
   ppvBias (1 / 10) (1 / 20) (1 / 5) (3 / 10) = 86 / 421 ∧
   ppvBias (1 / 10) (1 / 20) (4 / 5) (3 / 10) = 44 / 379 ∧
   ppvBias (1 / 1000) (1 / 20) (4 / 5) (4 / 5) = 7 / 6757 ∧
   ppvBias (1 / 1000) (1 / 20) (4 / 5) (1 / 5) = 3 / 2003)

/-- Verbatim English quote from `paper/main.tex` (SHA-256: `08db1ffe01665863dd476515872f1ad8e99a98dbea5f01891d0e8003835b8014`, Section 2):
"For all valid parameter tuples (R, α, β, u, n, BF) over ℝ:
(1) PPV_0 < 1/2 if and only if (1 - β)R < α, PPV_u < 1/2 if and only if
(1 - β + uβ)R < α + u(1 - α), PPV_n < 1/2 if and only if (1 - β^n)R < 1 - (1 - α)^n,
and PPV_BF > 1/2 if and only if R * BF > 1;
(2) whenever α < 1 - β and R > 0, increasing u strictly decreases PPV_u, with
PPV_u(·, 1) = R / (R + 1);
(3) for every u ∈ (0, 1) and α ∈ (0, 1], β ≥ 0, the effective bias Bayes factor is
strictly less than 1/u;
(4) whenever R > 0 and PPV_0 < 1/2, any observed Bayes factor BF > 1/R yields PPV_BF > 1/2; and
(5) all nine rows of Ioannidis (2005) Table 4 equal their exact reduced rational values,
with Rows 1-2 exceeding 1/2 and Rows 3-9 strictly below 1/2."

Independent transcription written directly from the explicit rational formulas. -/
def paper_claim : Prop :=
  (∀ R α β : ℝ, 0 ≤ R → 0 < α → β ≤ 1 →
    (((1 - β) * R) / ((1 - β) * R + α) < 1 / 2 ↔ (1 - β) * R < α)) ∧
  (∀ R α β u : ℝ, 0 ≤ R → 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 → 0 ≤ u →
    (((1 - β) * R + u * β * R) / ((1 - β) * R + α + u * β * R + u * (1 - α)) < 1 / 2 ↔
      (1 - β + u * β) * R < α + u * (1 - α))) ∧
  (∀ (R α β : ℝ) (n : ℕ), 0 ≤ R → 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 → 1 ≤ n →
    (((1 - β ^ n) * R) / ((1 - β ^ n) * R + (1 - (1 - α) ^ n)) < 1 / 2 ↔
      (1 - β ^ n) * R < 1 - (1 - α) ^ n)) ∧
  (∀ R bf : ℝ, 0 ≤ R → 0 ≤ bf → ((R * bf) / (R * bf + 1) > 1 / 2 ↔ R * bf > 1)) ∧
  (∀ R α β u₁ u₂ : ℝ, 0 < R → 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 → α < 1 - β → 0 ≤ u₁ → u₁ < u₂ →
    ((1 - β) * R + u₂ * β * R) / ((1 - β) * R + α + u₂ * β * R + u₂ * (1 - α)) <
    ((1 - β) * R + u₁ * β * R) / ((1 - β) * R + α + u₁ * β * R + u₁ * (1 - α))) ∧
  (∀ R α β : ℝ,
    ((1 - β) * R + 1 * β * R) / ((1 - β) * R + α + 1 * β * R + 1 * (1 - α)) = R / (R + 1)) ∧
  (∀ α β u : ℝ, 0 < α → α ≤ 1 → 0 ≤ β → 0 < u → u < 1 →
    ((1 - β) + u * β) / (α + u * (1 - α)) < 1 / u) ∧
  (∀ R α β bf : ℝ, 0 < R →
    ((1 - β) * R) / ((1 - β) * R + α) < 1 / 2 → 1 / R < bf →
    (R * bf) / (R * bf + 1) > 1 / 2) ∧
  ((((1 - (1 / 5 : ℝ)) * 1 + (1 / 10) * (1 / 5) * 1) /
      ((1 - (1 / 5)) * 1 + (1 / 20) + (1 / 10) * (1 / 5) * 1 + (1 / 10) * (1 - (1 / 20))) = 164 / 193) ∧
   (((1 - (1 / 20 : ℝ)) * 2 + (3 / 10) * (1 / 20) * 2) /
      ((1 - (1 / 20)) * 2 + (1 / 20) + (3 / 10) * (1 / 20) * 2 + (3 / 10) * (1 - (1 / 20))) = 386 / 453) ∧
   (((1 - (1 / 5 : ℝ)) * (1 / 3) + (2 / 5) * (1 / 5) * (1 / 3)) /
      ((1 - (1 / 5)) * (1 / 3) + (1 / 20) + (2 / 5) * (1 / 5) * (1 / 3) + (2 / 5) * (1 - (1 / 20))) = 88 / 217) ∧
   (((1 - (4 / 5 : ℝ)) * (1 / 5) + (1 / 5) * (4 / 5) * (1 / 5)) /
      ((1 - (4 / 5)) * (1 / 5) + (1 / 20) + (1 / 5) * (4 / 5) * (1 / 5) + (1 / 5) * (1 - (1 / 20))) = 3 / 13) ∧
   (((1 - (4 / 5 : ℝ)) * (1 / 5) + (4 / 5) * (4 / 5) * (1 / 5)) /
      ((1 - (4 / 5)) * (1 / 5) + (1 / 20) + (4 / 5) * (4 / 5) * (1 / 5) + (4 / 5) * (1 - (1 / 20))) = 28 / 163) ∧
   (((1 - (1 / 5 : ℝ)) * (1 / 10) + (3 / 10) * (1 / 5) * (1 / 10)) /
      ((1 - (1 / 5)) * (1 / 10) + (1 / 20) + (3 / 10) * (1 / 5) * (1 / 10) + (3 / 10) * (1 - (1 / 20))) = 86 / 421) ∧
   (((1 - (4 / 5 : ℝ)) * (1 / 10) + (3 / 10) * (4 / 5) * (1 / 10)) /
      ((1 - (4 / 5)) * (1 / 10) + (1 / 20) + (3 / 10) * (4 / 5) * (1 / 10) + (3 / 10) * (1 - (1 / 20))) = 44 / 379) ∧
   (((1 - (4 / 5 : ℝ)) * (1 / 1000) + (4 / 5) * (4 / 5) * (1 / 1000)) /
      ((1 - (4 / 5)) * (1 / 1000) + (1 / 20) + (4 / 5) * (4 / 5) * (1 / 1000) + (4 / 5) * (1 - (1 / 20))) = 7 / 6757) ∧
   (((1 - (4 / 5 : ℝ)) * (1 / 1000) + (1 / 5) * (4 / 5) * (1 / 1000)) /
      ((1 - (4 / 5)) * (1 / 1000) + (1 / 20) + (1 / 5) * (4 / 5) * (1 / 1000) + (1 / 5) * (1 - (1 / 20))) = 3 / 2003))

/-- Proof of the bundled formal claim from the library theorems. -/
theorem formal_claim_proved : formal_claim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R α β hR hα hβ; exact ppvBase_lt_half_iff hR hα hβ
  · intro R α β u hR hα0 hα1 hβ0 hβ1 hu0; exact ppvBias_lt_half_iff hR hα0 hα1 hβ0 hβ1 hu0
  · intro R α β n hR hα0 hα1 hβ0 hβ1 hn; exact ppvTeams_lt_half_iff hR hα0 hα1 hβ0 hβ1 hn
  · intro R bf hR hbf; exact ppvBF_gt_half_iff hR hbf
  · intro R α β u₁ u₂ hR hα0 hα1 hβ0 hβ1 hpow hu₁ hu
    exact ppvBias_strictAnti_u hR hα0 hα1 hβ0 hβ1 hpow hu₁ hu
  · intro R α β; exact ppvBias_one R α β
  · intro α β u hα0 hα1 hβ0 hu0 hu1; exact goodman_greenland_bias_cap hα0 hα1 hβ0 hu0 hu1
  · intro R α β bf hR hlow hbf; exact (goodman_greenland_flip hR hlow hbf).1
  · exact ⟨table4_row1_exact, table4_row2_exact, table4_row3_exact, table4_row4_exact,
      table4_row5_exact, table4_row6_exact, table4_row7_exact, table4_row8_exact,
      table4_row9_exact⟩

/-- Non-trivial equivalence between `formal_claim` and the independently transcribed
`paper_claim`, proved by unfolding the model definitions componentwise. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro R α β hR hα hβ; simpa [ppvBase] using h1 R α β hR hα hβ
    · intro R α β u hR hα0 hα1 hβ0 hβ1 hu0; simpa [ppvBias] using h2 R α β u hR hα0 hα1 hβ0 hβ1 hu0
    · intro R α β n hR hα0 hα1 hβ0 hβ1 hn; simpa [ppvTeams] using h3 R α β n hR hα0 hα1 hβ0 hβ1 hn
    · intro R bf hR hbf; simpa [ppvBF] using h4 R bf hR hbf
    · intro R α β u₁ u₂ hR hα0 hα1 hβ0 hβ1 hpow hu₁ hu
      simpa [ppvBias] using h5 R α β u₁ u₂ hR hα0 hα1 hβ0 hβ1 hpow hu₁ hu
    · intro R α β; simpa [ppvBias] using h6 R α β
    · intro α β u hα0 hα1 hβ0 hu0 hu1; simpa [effectiveBFBias] using h7 α β u hα0 hα1 hβ0 hu0 hu1
    · intro R α β bf hR hlow hbf; simpa [ppvBase, ppvBF] using h8 R α β bf hR hlow hbf
    · exact ⟨by simpa [ppvBias] using ht1, by simpa [ppvBias] using ht2,
        by simpa [ppvBias] using ht3, by simpa [ppvBias] using ht4,
        by simpa [ppvBias] using ht5, by simpa [ppvBias] using ht6,
        by simpa [ppvBias] using ht7, by simpa [ppvBias] using ht8,
        by simpa [ppvBias] using ht9⟩
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro R α β hR hα hβ; simpa [ppvBase] using h1 R α β hR hα hβ
    · intro R α β u hR hα0 hα1 hβ0 hβ1 hu0; simpa [ppvBias] using h2 R α β u hR hα0 hα1 hβ0 hβ1 hu0
    · intro R α β n hR hα0 hα1 hβ0 hβ1 hn; simpa [ppvTeams] using h3 R α β n hR hα0 hα1 hβ0 hβ1 hn
    · intro R bf hR hbf; simpa [ppvBF] using h4 R bf hR hbf
    · intro R α β u₁ u₂ hR hα0 hα1 hβ0 hβ1 hpow hu₁ hu
      simpa [ppvBias] using h5 R α β u₁ u₂ hR hα0 hα1 hβ0 hβ1 hpow hu₁ hu
    · intro R α β; simpa [ppvBias] using h6 R α β
    · intro α β u hα0 hα1 hβ0 hu0 hu1; simpa [effectiveBFBias] using h7 α β u hα0 hα1 hβ0 hu0 hu1
    · intro R α β bf hR hlow hbf; simpa [ppvBase, ppvBF] using h8 R α β bf hR hlow hbf
    · exact ⟨by simpa [ppvBias] using ht1, by simpa [ppvBias] using ht2,
        by simpa [ppvBias] using ht3, by simpa [ppvBias] using ht4,
        by simpa [ppvBias] using ht5, by simpa [ppvBias] using ht6,
        by simpa [ppvBias] using ht7, by simpa [ppvBias] using ht8,
        by simpa [ppvBias] using ht9⟩

/-- Public paper-side theorem obtained by transporting `formal_claim_proved` across
`intended_correspondence`. -/
theorem paper_claim_proved : paper_claim :=
  intended_correspondence.mp formal_claim_proved

end CleanroomPPV
