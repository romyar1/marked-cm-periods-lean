import ColmezArithmetic.CharacterConductor
import ColmezArithmetic.LineCharacter

/-!
# The conductor-discriminant term in induction of a line

The base may be nonnormal over the rationals. The discriminant
is that of the base, and the remaining logarithm is measured in
absolute norms of its ideals.
-/
noncomputable section
open NumberField Finset Module IntermediateField SharedLean.CM
open scoped Classical
namespace Colmez
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]

def relativeConductor [Algebra F K] (χ : (K ≃ₐ[F] K) →* ℂ) : ℂ :=
  (finrank ℚ F : ℂ) *
    ∑ g : K ≃ₐ[F] K, (1 - χ g) * differenceWeight K g

variable [IsGalois ℚ K] (H : Subgroup (K ≃ₐ[ℚ] K))

omit [IsGalois ℚ K] in
theorem weight_restrict (χ : H →* ℂ) :
    ∑ h : H, χ h * differenceWeight K h.val =
      ∑ g : K ≃ₐ[fixedField H] K, relativeLine H χ g * differenceWeight K g := by
  refine Fintype.sum_equiv (subgroupEquivAlgEquiv H).toEquiv _ _ fun h => ?_
  have he : relativeLine H χ (subgroupEquivAlgEquiv H h) = χ h := by simp [relativeLine]
  rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, he]
  rfl

theorem conductor_induction (χ : H →* ℂ) :
    conductor K (H.indClassFun χ) = (Real.log ((discr (fixedField H)).natAbs : ℝ) : ℂ) +
      relativeConductor (relativeLine H χ) := by
  have : IsGalois (fixedField H) K := .tower_top_of_isGalois ℚ (fixedField H) K
  have he : finrank ℚ (fixedField H) = H.index := by
    rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
  have hd : (Real.log ((discr (fixedField H)).natAbs : ℝ) : ℂ) =
      (H.index : ℂ) * (Real.log (rootDiscr (fixedField H)) : ℂ) := by
    rw [log_rootDiscr, ← he, Complex.ofReal_div, Complex.ofReal_natCast]
    exact (mul_div_cancel₀ _ (by exact_mod_cast
      (finrank_pos (R := ℚ) (M := fixedField H)).ne')).symm
  rw [conductor_differences, relativeConductor]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, one_mul]
  rw [differenceWeight_total, degree_ind_class, map_one, mul_one,
    weight_reciprocity (isClass_line χ) (differenceWeight_class K), weight_restrict,
    differenceWeight_relative, Real.log_div (rootDiscr_pos K).ne'
      (rootDiscr_pos (fixedField H)).ne', Complex.ofReal_sub, he, hd]
  ring

end Colmez
