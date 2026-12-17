import ColmezArithmetic.SeparationWeilCriterion
import ColmezArithmetic.SeparationWeilIntegralStage

/-!
# The stage construction from the completed local models
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} (s : a.Stage x)
    (M : MarkedSplitting ω j τ s.field)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1500000 in
theorem preparation_of_completed (hc : D x * A x = T x) :
    letI := s.weil.some.data
    CompleteCriterion s.L → Nonempty (s.WeilPrepared M) := by
  let := s.weil.some.data
  intro good
  exact s.preparation_of_integral M ((s.projective_torus hc).signed_model.integral good)

end Colmez.ChosenBottom.Stage
