import ColmezArithmetic.CanonicalMeanPositive
import ColmezArithmetic.GraphCompatibleModels
import ColmezArithmetic.DirectSign

/-!
# Lower bounds for a CM type and for the quadratic mean

The comparison for one type uses its CM normal closure. The geometric
mean of a Galois CM field therefore satisfies the lower bound without
any averaging hypothesis.
-/
noncomputable section
open NumberField SharedLean.CM Module Finset
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem canonicalArtinHeight_le (S : EmbeddingType E) :
    canonicalArtinHeight S ≤ (stableFaltingsHeight S : ℂ) := by
  let ω : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact sub_nonneg.mp (ComponentPositive.height_nonneg (component_positive ω) (splittingMap E ω)
    compatible_models (splitMark (IsAlgClosed.lift : E →ₐ[ℚ] ℂ)) S)

theorem sumHeightFormula_iff_heights (E : Type) [Field E] [NumberField E] [IsCMField E] :
    SumHeightFormula E ↔
      ∀ S : EmbeddingType E, (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S := by
  let ω : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨ComponentPositive.height_of_sum (component_positive ω) (splittingMap E ω)
    compatible_models (splitMark (IsAlgClosed.lift : E →ₐ[ℚ] ℂ)),?_⟩
  intro h
  exact sum_congr rfl fun S _ => h S

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

theorem quadraticMeanValue_le :
    quadraticMeanValue K ≤
      (∑ S : EmbeddingType K, typeHeight S) / 2 ^ finrank ℚ (maximalRealSubfield K) :=
  ComponentPositive.mean_le (component_positive IsAlgClosed.lift) compatible_models K

theorem meanFormula_iff_upperBound : MeanFormula K ↔ MeanUpperBound K :=
  (meanFormula_iff_sumHeightFormula K).trans
    (ComponentPositive.sumHeightFormula_iff_le (component_positive IsAlgClosed.lift) compatible_models)

theorem meanUpperBound_iff_heights :
    MeanUpperBound K ↔
      ∀ S : EmbeddingType K, (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S :=
  (meanFormula_iff_upperBound K).symm.trans
    ((meanFormula_iff_sumHeightFormula K).trans (sumHeightFormula_iff_heights K))

end Colmez
