import ColmezArithmetic.NewmanQuadraticNorm

/-!
# The number of types and the change of metric in the average

A reference CM type identifies all CM types with its power set. The
Yuan–Zhang squared norm is the Colmez squared norm times (2π)⁻ᵍ, so
passing back to Colmez's height subtracts g log(2π)/2.
-/

noncomputable section
open NumberField SharedLean.CM Module Finset
open scoped Real Classical
namespace Colmez
variable {G : Type*} [Group G] (c : Conjugation G)

/-- A subset of a fixed type specifies exactly which choices to keep. -/
def choicesEquiv (T : c.CMType) : c.CMType ≃ Set T.val where
  toFun S := {x | x.val ∈ S.val}
  invFun U := ⟨{x | if hx : x ∈ T.val then ⟨x, hx⟩ ∈ U
    else ⟨c.val * x, (T.property x).mpr hx⟩ ∉ U}, by
    intro x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : x ∈ T.val
    · rw [dite_eq_right (mt (T.property x).mp (not_not.mpr hx)), dite_eq_left hx]
      simp
    · rw [dite_eq_left ((T.property x).mpr hx), dite_eq_right hx, not_not]⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    simp only [Set.mem_ofPred_eq]
    split
    · rfl
    · simp [S.property]
  right_inv U := by
    ext x
    simp

variable (K : Type*) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
local notation "F" => maximalRealSubfield K

theorem genus_eq_real_degree : genus (K ≃ₐ[ℚ] K) = (finrank ℚ F : ℂ) := by
  rw [genus, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    ← finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K]
  push_cast
  ring

theorem card_galois_types : Fintype.card (conjugation K).CMType = 2 ^ finrank ℚ F := by
  obtain ⟨T⟩ := (conjugation K).type_exists
  have ht : Fintype.card T.val = finrank ℚ F := by
    have he := (type_mass _ T).trans (genus_eq_real_degree K)
    simp only [ind, sum_boole] at he
    rw [Fintype.card_subtype]
    exact_mod_cast he
  rw [Fintype.card_congr (choicesEquiv _ T), Fintype.card_set, ht]

theorem card_embedding_types (τ : K →ₐ[ℚ] ℂ) : Fintype.card (EmbeddingType K) = 2 ^ finrank ℚ F := by
  rw [Fintype.card_congr (typeEquiv K τ), card_galois_types]

/-- Effect of the ratio of *squared* norms on an arithmetic degree.
The contribution away from the archimedean metric is the same on both sides. -/
theorem colmez_metric_shift (g : ℕ) {Y C : ℝ} (hC : 0 < C)
    (hYC : Y = C * ((2 * π) ^ g)⁻¹) (finite : ℝ) :
    (finite - Real.log Y / 2) - g * Real.log (2 * π) / 2 = finite - Real.log C / 2 := by
  rw [hYC, Real.log_mul hC.ne' (by positivity), Real.log_inv, Real.log_pow]
  ring

end Colmez
