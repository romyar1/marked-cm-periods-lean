import ColmezArithmetic.StageFamilyModel
import ColmezArithmetic.ConjStage
import ColmezArithmetic.SeparationWeilChooseFamily
import ColmezArithmetic.HeightExistence

/-!
# Polarized models from the local good reduction criterion

The auxiliary field and the polarized schemes are constructed for
every sufficiently large stage, uniformly in the marked splitting.
-/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Classical
namespace Colmez.ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}

set_option synthInstance.maxHeartbeats 320000 in
set_option maxHeartbeats 2500000 in
theorem polarized_of_reduction (a : ChosenBottom S ((ω.comp j).comp τ))
    (good : CompletedReduction) : PolarizedModels (ω := ω) (j := j) (τ := τ) a := by
  filter_upwards [marks_count] with x hc s M
  let : WeilData s.L := s.weil.some.data
  obtain ⟨P⟩ := s.preparation_of_completed M hc (good s.L)
  obtain ⟨F⟩ := P.family M.ρ
  exact ⟨_,s.polarized_of_family M P F (s.family_conjugate M P F)⟩

end Colmez.ChosenBottom
