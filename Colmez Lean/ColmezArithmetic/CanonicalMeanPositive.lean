import ColmezArithmetic.CanonicalMean
import ColmezArithmetic.RectZero

/-!
# The lower bound for the geometric mean from positivity

The sum of the marked errors is independent of the compatible models.
Nonnegativity gives the lower bound and leaves only an upper bound to
prove the mean formula.
-/
noncomputable section
open NumberField SharedLean.CM Module Finset
open scoped Classical Real ComplexOrder
namespace Colmez.ComponentPositive
variable {ω : Qbar →ₐ[ℚ] ℂ} (pos : ComponentPositive ω) (models : CompatibleModels)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
include pos models

theorem mean_le :
    quadraticMeanValue K ≤
      (∑ S : EmbeddingType K, typeHeight S) / 2 ^ finrank ℚ (maximalRealSubfield K) := by
  let j : K →ₐ[ℚ] Qbar := IsAlgClosed.lift
  have h : 0 ≤ ∑ S : EmbeddingType K,
      ((stableFaltingsHeight S : ℂ) - canonicalArtinHeight S) :=
    sum_nonneg fun S _ => pos.height_nonneg j models (AlgHom.id ℚ K) S
  rw [sum_height_gap,Complex.zero_le_real,sub_nonneg] at h
  exact (le_div_iff₀ (by positivity)).mpr h

variable {K}

theorem meanFormula_of_le (h : MeanUpperBound K) : MeanFormula K :=
  le_antisymm h (pos.mean_le models K)

theorem sumHeightFormula_iff_le : SumHeightFormula K ↔ MeanUpperBound K := by
  rw [← meanFormula_iff_sumHeightFormula]
  exact ⟨fun h => le_of_eq (show _ = quadraticMeanValue K from h),pos.meanFormula_of_le models⟩

end Colmez.ComponentPositive
