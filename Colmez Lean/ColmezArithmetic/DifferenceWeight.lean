import ColmezArithmetic.ProjectionNorm
import ColmezArithmetic.RelativeAxis
import SharedLean.CM.WeightedBreaks

/-!
# The global Artin conductor as a weighted character sum

The logarithm of the norm of the conjugate-difference ideal is a
class function. Its full sum is the logarithmic root discriminant.
Restriction of the sum to a relative Galois group gives the
logarithm of the quotient of root discriminants.
-/
noncomputable section
open SharedLean.CM NumberField Finset Module
open scoped Classical
namespace Colmez
variable {G : Type*} [Group G] (K : Type) [Field K] [NumberField K]
    [MulSemiringAction G (𝓞 K)]

def differenceWeight (g : G) : ℂ :=
  ((Real.log ((conjugateDifference g (𝓞 K)).absNorm : ℝ) / finrank ℚ K : ℝ) : ℂ)

theorem differenceWeight_class : IsClass (differenceWeight K : G → ℂ) := by
  intro s g
  let e := MulSemiringAction.toRingEquiv G (𝓞 K) s
  have he : (conjugateDifference (s * g * s⁻¹) (𝓞 K)).absNorm =
      (conjugateDifference g (𝓞 K)).absNorm := by
    rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    symm
    refine Nat.card_congr (Ideal.quotientEquiv _ _ e ?_).toEquiv
    rw [conjugateDifference, conjugateDifference, Ideal.map_span, ← Set.range_comp]
    apply congrArg Ideal.span
    symm
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨s • y, ?_⟩
      change _ = s • (g • y - y)
      simp [mul_smul, smul_sub]
    · rintro ⟨y,rfl⟩
      refine ⟨s⁻¹ • y, ?_⟩
      change s • (g • (s⁻¹ • y) - s⁻¹ • y) = _
      simp [mul_smul, smul_sub]
  rw [differenceWeight, differenceWeight, he]

theorem differenceWeight_one : differenceWeight K (1 : G) = 0 := by
  have he : conjugateDifference (1 : G) (𝓞 K) = ⊥ := by
    simp [conjugateDifference]
  simp [differenceWeight, he]

theorem sum_differenceWeight [Fintype G] [FaithfulSMul G (𝓞 K)] :
    ∑ g : G, differenceWeight K g =
      ((Real.log ((∏ g ∈ univ.erase (1 : G), conjugateDifference g (𝓞 K)).absNorm : ℝ) /
        finrank ℚ K : ℝ) : ℂ) := by
  have hn (g : G) (hg : g ∈ univ.erase (1 : G)) :
      ((conjugateDifference g (𝓞 K)).absNorm : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp
      (conjugateDifference_ne_bot (mem_erase.mp hg).1 (𝓞 K)))
  rw [← add_sum_erase _ _ (mem_univ (1 : G)), differenceWeight_one, zero_add,
    map_prod, Nat.cast_prod, Real.log_prod hn, sum_div, Complex.ofReal_sum]
  rfl

local notation "A" => (K ≃ₐ[ℚ] K)

theorem absolute_product [IsGalois ℚ K] :
    differentIdeal ℤ (𝓞 K) = ∏ g ∈ univ.erase (1 : A), conjugateDifference g (𝓞 K) := by
  have h := integer_full_product K
  unfold FullProduct at h
  rw [full_axis_eq_different] at h
  simpa only [integerFamily, actionFamily_difference] using h

theorem differenceWeight_total [IsGalois ℚ K] :
    ∑ g : A, differenceWeight K g = (Real.log (rootDiscr K) : ℂ) := by
  let := integer_aut_faithful K
  rw [sum_differenceWeight, ← absolute_product, absNorm_differentIdeal K (𝓞 K), log_rootDiscr]

theorem differenceWeight_relative (F : Type) [Field F] [NumberField F] [Algebra F K]
    [IsGalois F K] :
    ∑ g : K ≃ₐ[F] K, differenceWeight K g =
      (Real.log (rootDiscr K / rootDiscr F) : ℂ) := by
  let : FaithfulSMul (K ≃ₐ[F] K) (𝓞 K) := IsGaloisGroup.faithful (𝓞 F)
  rw [sum_differenceWeight, ← relative_different_product, log_rootDiscr_ratio]

end Colmez
