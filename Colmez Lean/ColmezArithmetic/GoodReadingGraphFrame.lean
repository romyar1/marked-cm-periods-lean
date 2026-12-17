import ColmezArithmetic.GoodReadingGraphGerm
import ColmezArithmetic.GoodReadingGraphAbstract

/-!
# The integral neighbourhood and its trace comparison frame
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
theorem graph_open {i : P.I} (hi : P.IntegralOpen p ι i) :
    LandsIn (0 : Over.mk (Spec.map (ofHom (integralAt p ι))) ⟶ B.C.A).left
      (P.graph.opens (ratioIndex i)) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact ratio_zero P.line s.traceScalar hi

set_option maxHeartbeats 200000 in
omit [IsGalois ℚ K] in
theorem graph_frame_at (hξ : complexPlace p ι ξ = σ₀)
    {i : P.I} (hi : P.IntegralOpen p ι i)
    {u : ((P.I × P.I × P.I) × (P.I × P.I) × P.I) → PointFn B.C.A.left}
    (hu : P.graph.IsFrame u) :
    ∃ G, ReadsFrame ξ (s.modelParameters M B p ι e).zero
        (B.C.integralOrigin p ι).affine.universal (normalized G) ∧
      Taylor G (fun w => u (ratioIndex i) (of ℂ) (P.point (P.argument e w))) ∧
      u (ratioIndex i) (of ℂ) (P.point (P.argument e 0)) ≠ 0 ∧
      ∀ v : I → ℂ, ∀ᶠ z : ℂ in 𝓝 0, LandsIn (P.point (P.argument e (z • v)))
        (P.graph.opens (ratioIndex i)) :=
  P.frame_at p ι e ξ hξ hu (P.graph_open p ι hi)
    (P.trace_inside i (P.inside_complex p ι ξ hξ hi))

end Colmez.ChosenBottom.Stage.PrincipalFrames
