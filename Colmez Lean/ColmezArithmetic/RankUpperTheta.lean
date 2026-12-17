import ColmezArithmetic.RankTripleMap
import Lib.Weil.CompactLift.DefiniteThetaLift

/-!
# The algebraic upper arrows are theta lifts

Both factors of the scale are nonzero at every infinite place. The
constant family on a singleton suffices for the two-edge integral.
-/
noncomputable section
open New New.Space New.Kernel NumberField SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankScalar Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ)

omit [WeilData s.L] in
theorem upper_scale_ne (v : InfinitePlace s.L) :
    s.auxiliaryScale hx l (s.branch hx l hc) v * s.direction M B g σ₀ v ≠ 0 := by
  apply mul_ne_zero _ (s.direction_ne M B g σ₀ v)
  have he := s.scale_norm hx l (s.branch hx l hc) (RingHom.id ℂ) v
  have hn : (↑(l.p₀ * l.p₁ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero l.first.prime.ne_zero l.second.prime.ne_zero)
  intro hz
  apply hn
  simpa [hz] using he.symm

set_option maxHeartbeats 1100000 in
theorem upper_is_theta (r : ℕ) (hr : r < m x) :
    IsThetaLift (s.diagram hx).input ((s.diagram hx).sourceTwist r)
      ((s.diagram hx).sourceTwist (r+1))
      (fun _ : Unit ↦ s.arrowChar (s.characters hx l hc).u r)
      (fun _ ↦ (s.upperEdge hx l hc M B g σ₀ r).lift) := by
  let : Nonempty (Rows x r) := ⟨s.distinguishedRow hx r⟩
  rw [upperEdge,upperKernels,dite_eq_left hr]
  exact isThetaLift_thetaKernel (s.upper_scale_ne hx l hc M B g σ₀)

end Colmez.ChosenBottom.Stage
