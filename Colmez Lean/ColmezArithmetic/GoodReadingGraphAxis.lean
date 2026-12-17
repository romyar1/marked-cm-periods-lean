import ColmezArithmetic.GoodReadingGraphFrame

/-!
# The normalized trace identity under a compatible diagonal action
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {h : B.Eigenchart}
    (P : s.PrincipalFrames M B g σ₀ h)

open Local.FrameReading HodgeChart MvPowerSeries
attribute [local instance] Colmez.ChosenBottom.Stage.rayPrime
variable [IsGalois ℚ K] (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])

open Local.Good Local.Ordinary Filter
open scoped Topology

omit [IsGalois ℚ K] in
theorem graph_for_action (hξ : complexPlace p ι ξ = σ₀)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {i : P.I} (hi : P.IntegralOpen p ι i)
    {F : MvPowerSeries I ℂ} (hF : Taylor F (fun w => P.value (P.argument e w) i))
    (hF₀ : F.constantCoeff ≠ 0) (q : I → ℂ)
    (hq : ∀ w : I → ℂ, P.argument e (q*w) = diagonal s.traceScalar (P.argument e w)) :
    ∃ V, ReadsFrame ξ (s.modelParameters M B p ι e).zero
        (B.C.integralOrigin p ι).affine.universal V ∧
      normalized F ^ 2 * rescale q (normalized F) = V * rescale (1 + q) (normalized F) := by
  have h₀ := P.inside_complex p ι ξ hξ hi
  obtain ⟨u,hu⟩ := P.trace_frame hj
  obtain ⟨G,hG,hg,hg₀,near⟩ := P.graph_frame_at p ι e ξ hξ hi hu
  refine ⟨_,hG,hF.graph hg q (by rw [← hF.origin]; exact hF₀) hg₀ ?_⟩
  intro v
  filter_upwards [near v] with z hz
  rw [add_mul,one_mul,P.argument_add,hq,P.argument_zero]
  exact P.trace_reading hj hu i h₀ (P.argument e (z • v)) hz

end Colmez.ChosenBottom.Stage.PrincipalFrames
