import ColmezArithmetic.GoodReadingPrincipalAction
import ColmezArithmetic.GoodReadingGraph
import ColmezArithmetic.GoodReadingOpens

/-!
# Derivation of the formal trace graph over the integral model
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

set_option maxHeartbeats 600000 in
omit [IsGalois ℚ K] in
theorem frame_at (hξ : complexPlace p ι ξ = σ₀)
    {J : Type} {L : LineBundle B.C.A.left J} {u : J → PointFn B.C.A.left}
    (hu : L.IsFrame u) {j : J}
    (hy₀ : LandsIn (0 : Over.mk (Spec.map (ofHom (integralAt p ι))) ⟶ B.C.A).left (L.opens j))
    (hx₀ : LandsIn (P.point 0) (L.opens j)) :
    ∃ G, ReadsFrame ξ (s.modelParameters M B p ι e).zero
        (B.C.integralOrigin p ι).affine.universal (normalized G) ∧
      Taylor G (fun w => u j (of ℂ) (P.point (P.argument e w))) ∧
      u j (of ℂ) (P.point (P.argument e 0)) ≠ 0 ∧
      ∀ v : I → ℂ, ∀ᶠ z : ℂ in 𝓝 0, LandsIn (P.point (P.argument e (z • v))) (L.opens j) := by
  have hr := P.represents p ι e ξ hξ
  have hy := in_open (B.C.integralOrigin p ι).affine.universal_based hy₀
  have hx : LandsIn (P.point (P.argument e 0)) (L.opens j) := by rwa [P.argument_zero]
  have ht : LandsIn (s.modelPoint M B p ι e ξ) (L.opens j) :=
    hy.comp (changeToComplex (ofHom (integralAt p ι)) ξ (s.modelParameters M B p ι e).zero).left
  exact ⟨u j _ (s.modelPoint M B p ι e ξ),⟨J,L,u,j,hu,hy,rfl⟩,
    hr.regular (hu.1.1 j) hx ht,(hu.2 j _ _ hx).ne_zero,hr.near hx⟩

set_option maxHeartbeats 1350000 in
omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem trace_germ (hξ : complexPlace p ι ξ = σ₀)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {u : ((P.I × P.I × P.I) × (P.I × P.I) × P.I) → PointFn B.C.A.left}
    (hu : P.graph.IsFrame u) {i : P.I} (hi : LandsIn (P.point 0) (P.line.opens i))
    (w : I → ℂ) (hw : LandsIn (P.point (P.argument e w)) (P.graph.opens (ratioIndex i))) :
    let q := scalars ξ.symm.toRingHom
      (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data))
    let f := fun v => P.value (P.argument e v) i
    let g := fun v => u (ratioIndex i) (of ℂ) (P.point (P.argument e v))
    g w * f ((1+q) * w) * (f 0 * f 0) = g 0 * (f w * f w * f (q * w)) := by
  dsimp only
  rw [add_mul,one_mul,P.argument_add,P.trace_input p ι e ξ hξ,P.argument_zero]
  exact P.trace_reading hj hu i hi _ hw


end Colmez.ChosenBottom.Stage.PrincipalFrames
