import ColmezArithmetic.LocalJetProduct
import ColmezArithmetic.GoodCommonDisplacements
import ColmezArithmetic.StageLocalFamily

/-!
# A common integral frame on every edge

Apply the integral lift to the finite collection of displacements on
all cells of the chosen generators at one edge. The auxiliary norm
identity works also at primes dividing that norm.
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
variable (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])


open Local.Good Local.Ordinary Terminal


open Scales
variable (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

set_option maxHeartbeats 1350000 in
theorem common_jets (η : ℂ ≃+* PadicAlgCl p.val)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) (hP : P.RigidOpen) :
    s.CommonJets hx l hc p η (s.direction M B g σ₀) (P.coefficient σ₀) M B σ₀ := by
  intro r hr J _ u hu
  let b := (s.branch hx l hc).aux
  have hn := Nat.mul_ne_zero l.first.prime.ne_zero l.second.prime.ne_zero
  obtain ⟨U,hU,hV⟩ := P.common_displacements p η hj hP b hn (s.branch hx l hc).aux_norm
    (fun y : J × Cells x r => u y.1 y.2) (fun y _ => hu y.1 y.2)
  exact ⟨U,hU,fun j => Local.matrix_of_primitive η b (s.direction M B g σ₀)
    (P.coefficient σ₀) (u j) (fun k => hV (j,k))⟩

end Colmez.ChosenBottom.Stage.PrincipalFrames
