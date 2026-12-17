import ColmezArithmetic.GoodJacobianComparison
import ColmezArithmetic.GoodLatticeData
import ColmezArithmetic.StageMeans

/-!
# The smooth Jacobian on the global tangent lattice in the model field
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
open Local.Good Local.Ordinary Tate.FormalInverse

variable {I T : Type} (e : I ≃ InfinitePlace s.L)

/-- The integral Lie lattice of the model, written in the order
of diagonal axes chosen by the local expansion. -/
def embeddedTangent (v : B.C.lattice) (q : I) : ℂ_[p.val] :=
  (ι (v.val (s.index M B (e q))) : PadicAlgCl p.val)

omit [IsGalois ℚ K] in
theorem embeddedTangent_action (z : 𝓞 s.L) (v : B.C.lattice) :
    s.embeddedTangent M B p ι e
      (New.Colmez.latticeAction (fun k => integralLabel (B.φ.comp (B.τ k)))
        B.C.lattice B.frame.stable z v) =
      s.integerAction M B p ι e z * s.embeddedTangent M B p ι e v := by
  funext q
  have he : B.τ (s.index M B (e q)) = s.label M (e q) := by
    exact AlgHom.ext fun y => (ω.comp M.ι).injective
      ((AlgHom.congr_fun (s.index_spec M B (e q)) y).trans
        (AlgHom.congr_fun (s.label_spec M (e q)) y).symm)
  change (ι (B.φ (B.τ (s.index M B (e q)) z.val) * v.val (s.index M B (e q))) : ℂ_[p.val]) =
    (ι (B.φ (s.label M (e q) z.val)) : ℂ_[p.val]) * ι (v.val (s.index M B (e q)))
  rw [he,map_mul,UniformSpace.Completion.coe_mul]
  rfl

variable [Fintype I] [Fintype T] (P : Parameters I T p.val)

def IntegralJacobian : Prop :=
  JacobianComparison B.C.lattice (placeOfEmb ι).asIdeal (residueEmbedding p ι _ rfl)
    (jac P.u) (s.embeddedTangent M B p ι e)

omit [IsGalois ℚ K] in
theorem frameComparison_of_chart (h : s.IntegralJacobian M B p ι e P) :
    FrameComparison B.frame (residueEmbedding p ι _ rfl) (jac P.u) (s.integerAction M B p ι e) :=
  frameComparison_of_jacobian B.frame B.C.fg h (s.embeddedTangent_action M B p ι e)
end Colmez.ChosenBottom.Stage
