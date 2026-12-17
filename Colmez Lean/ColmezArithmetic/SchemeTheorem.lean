import ColmezArithmetic.PolarizationTheorem
import ColmezArithmetic.HeightChosen
import ColmezArithmetic.CanonicalStability

/-!
# The period formula and the stable height of every split CM type

No choice of heights or of abelian schemes occurs in the hypotheses.
The single equation MeanFormula uses the model-independent type height.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 1200000 in
theorem period_and_height_of_schemes (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (hyz : MeanFormula K) (good : CompletedReduction)
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.PolarizedModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (_ : E →ₐ[ℚ] K) (S : EmbeddingType E),
      (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S) := by
  obtain ⟨hper,hh⟩ := period_and_height_of_polarizations ω j P hp typeHeight
    (fun T => good.realized ω j T (AlgHom.id ℚ K)) ((realAverage_iff K _).mpr hyz) input
  refine ⟨hper,?_⟩
  intro E _ _ _ ρ S
  rw [← artinHeightAt_eq_canonical ρ (ω.comp j)]
  exact hh E S (typeHeight S) (good.realized ω j S ρ)

end Colmez
