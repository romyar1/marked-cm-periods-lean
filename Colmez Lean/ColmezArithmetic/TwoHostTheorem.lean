import ColmezArithmetic.ReductionTheorem
import ColmezArithmetic.HostMarks
import ColmezArithmetic.SeparationHostField
import SharedLean.CM.TwoHostsInflation

/-! Restriction of complex conjugation along a CM field embedding. -/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {K M E : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
    [Field M] [NumberField M] [IsCMField M] [Field E] [NumberField E] [IsCMField E]

theorem restrictAlong_conjugation (φ : K →ₐ[ℚ] M) :
    restrictAlong φ (conjugation M).val = (conjugation K).val := by
  let η : M →ₐ[ℚ] ℂ := IsAlgClosed.lift
  ext x
  apply φ.injective
  change φ (restrictAlong φ (conjugation M).val x) = φ ((conjugation K).val x)
  rw [restrictAlong_apply]
  apply η.injective
  exact (IsCMField.complexEmbedding_complexConj M η.toRingHom (φ x)).trans
    (IsCMField.complexEmbedding_complexConj K (η.comp φ).toRingHom x).symm

end Colmez
