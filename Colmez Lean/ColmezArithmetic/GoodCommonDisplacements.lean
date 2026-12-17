import ColmezArithmetic.GoodCommonLift
import ColmezArithmetic.GoodCommonPower
import ColmezArithmetic.StageRigidOpen

/-!
# A common Poincaré frame for countably many actual finite-adelic translates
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

set_option maxHeartbeats 420000 in
omit [IsGalois ℚ K] in
theorem common_displacements (η : ℂ ≃+* PadicAlgCl p.val)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) (hP : P.RigidOpen)
    (β : 𝓞 s.L) {n : ℕ} (hn : n ≠ 0) (he : β * star β = n)
    {J : Type} [Countable J] (z : J → 𝔸f s.L)
    (hz : ∀ j, (fun _ : Unit => z j) ∈ localPeriods Unit p.val
      (algebraMap s.L (𝔸f s.L) (star (β : s.L)))) :
    ∃ U, s.PoincareFrame M B p (η.toRingHom.comp σ₀) (Equiv.refl _) U ∧
      ∀ j, SmoothDisplacement (s.modelParameters M B p (η.toRingHom.comp σ₀) (Equiv.refl _))
        U (MvPowerSeries.map (complexToCp η)
          (primitiveJet β (s.direction M B g σ₀) (P.coefficient σ₀) (z j))) := by
  let ι := η.toRingHom.comp σ₀
  let v := Equiv.refl (InfinitePlace s.L)
  let V (j : J) := primitiveJet β (s.direction M B g σ₀) (P.coefficient σ₀) (z j)
  obtain ⟨ξ,hξ,hV⟩ := comparison_family σ₀ p η V
  have hi := hP.integral p ι
  obtain ⟨F,hF,hU,hpow⟩ := P.common_power p ι v ξ hξ hj hi
  refine ⟨MvPowerSeries.map ξ.toRingHom (normalized F) ^ n,hpow n,fun j => ?_⟩
  have hv := P.lift_primitive_jet p ι ξ hξ hi hF hU β hn he (hz j)
  change SmoothDisplacement (s.modelParameters M B p ι v)
    (MvPowerSeries.map ξ.toRingHom (normalized F) ^ n) (MvPowerSeries.map ξ.toRingHom (V j)) at hv
  rw [hV j] at hv
  exact hv


end Colmez.ChosenBottom.Stage.PrincipalFrames
