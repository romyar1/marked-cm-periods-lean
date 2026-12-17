import ColmezArithmetic.RetractStage
import ColmezArithmetic.SeparationWeilConditional

/-!
# From completed CM models to geometric heights

Only the local good reduction theorem is used here. Neither a period
comparison nor a mean value of heights enters the construction.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez

def CompletedReduction : Prop :=
  ∀ (F : Type) [Field F] [CMType F] [WeilData F], CompleteCriterion F

variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar) (S : EmbeddingType E) (ρ : E →ₐ[ℚ] K)

include ρ in
set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 1800000 in
theorem dual_height_of_reduction (good : CompletedReduction) :
    ∃ h, DualHeight (ω.comp j) S h := by
  apply exists_dual_of_stage ω j S ρ
  intro τ b x hc s M
  let := s.weil.some.data
  exact s.preparation_of_completed M hc (good s.L)

end Colmez
