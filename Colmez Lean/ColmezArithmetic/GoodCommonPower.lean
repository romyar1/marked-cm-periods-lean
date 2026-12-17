import ColmezArithmetic.GoodCommonReading
import ColmezArithmetic.GoodCommonPowers
import ColmezArithmetic.StageRigidOpen

/-!
# A single Taylor frame with all its positive powers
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


open Local.Good Local.Ordinary Terminal

set_option maxHeartbeats 210000 in
omit [IsGalois ℚ K] in
theorem common_power (hξ : complexPlace p ι ξ = σ₀)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hi : P.IntegralOpen p ι P.k) :
    ∃ F : MvPowerSeries I ℂ,
      Taylor F (fun w => P.value (P.argument e w) P.k) ∧
      s.PoincareFrame M B p ι e (MvPowerSeries.map ξ.toRingHom (normalized F)) ∧
      ∀ n : ℕ, s.PoincareFrame M B p ι e (MvPowerSeries.map ξ.toRingHom (normalized F) ^ n) := by
  obtain ⟨F,hF,_⟩ := P.value_taylor e (P.inside_complex p ι ξ hξ hi)
  refine ⟨F,hF,?_⟩
  exact s.poincare_powers_of_reading M B p ι e (P.polarization p ι e ξ hξ hj hi hF)


end Colmez.ChosenBottom.Stage.PrincipalFrames
