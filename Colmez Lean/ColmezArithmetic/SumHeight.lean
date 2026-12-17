import ColmezArithmetic.HeightChosen
import ColmezArithmetic.CanonicalStability
import ColmezArithmetic.ModelTheorem

/-!
# The discrepancy of a height over an arbitrary splitting field

The sum over marks of the period discrepancies equals the difference
between the geometric height and the Artin expression. We keep the
field of the CM type separate from the Galois field used for periods.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]

def SumHeightFormula (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop :=
  (∑ S : EmbeddingType E, (stableFaltingsHeight S : ℂ)) =
    ∑ S : EmbeddingType E, canonicalArtinHeight S

variable (good : CompletedReduction) (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P) (ρ : E →ₐ[ℚ] K)
include good hp ρ

set_option maxHeartbeats 1300000 in
theorem height_discrepancy (S : EmbeddingType E) :
    discrepancy (periodOn P j) (artinZ K 0) (total (splitType (ω.comp j) S)) =
      (stableFaltingsHeight S : ℂ) - canonicalArtinHeight S := by
  obtain ⟨A,he⟩ := RealizedHeight.model _ _ (good.realized ω j S ρ)
  have hb := A.model.period_height (A.model.periods _ (hp.symbols A.model A.eigenchart))
  rw [A.height_eq,he] at hb
  rw [← artinHeightAt_eq_canonical ρ (ω.comp j),stableFaltingsHeight,hb]
  simp only [discrepancy,LinearMap.sub_apply,LinearMap.comp_apply,dual_total,artinHeightAt]
  ring

theorem sumHeight_iff_discrepancy :
    SumHeightFormula E ↔
      ∑ S : EmbeddingType E, discrepancy (periodOn P j) (artinZ K 0) (total (splitType (ω.comp j) S)) = 0 := by
  simp_rw [height_discrepancy good ω j P hp ρ]
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  rfl

end Colmez
