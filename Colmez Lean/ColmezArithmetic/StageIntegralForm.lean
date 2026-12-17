import ColmezArithmetic.RankStageTensor
import ColmezArithmetic.RankBranchRestriction

/-!
# The output of the integral is an algebraic automorphic form

This is the upper row order itself, with the actual branching
scalar. In particular its values at rational translates are determined
by the final weight representation.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

theorem original_intertwines :
    IntertwinesBlock (s.lastRow hx) (s.diagram hx).twist (s.diagram hx).twist
      ((s.branch hx l hc).B.map (Int.cast : ℤ → ℂ)) := by
  intro g y hy
  have he := s.covariance hx l hc ℂ g 1 y hy
  simpa using he

variable [WeilData s.L] (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)

set_option maxHeartbeats 800000 in
def integralForm (φ : s.Source hx l hc) :
    AlgForm (EndRows x) (s.diagram hx).output (s.diagram hx).twist :=
  s.branchScalar hx l hc • restrictBlock (s.original_intertwines hx l hc)
    (s.upperLifted hx l hc M B g σ (s.analyticTensor hx l hc M B g σ c T₀) φ)

set_option maxHeartbeats 800000 in
theorem integral_form (φ : s.Source hx l hc) (p : s.Points) :
    s.integral hx l hc M B g σ c T₀ φ p = (s.integralForm hx l hc M B g σ c T₀ φ).val p := by
  rw [s.integral_upperLifted]
  rfl

end Colmez.ChosenBottom.Stage
