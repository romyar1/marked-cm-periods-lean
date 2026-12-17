import ColmezArithmetic.GoodLocalGerm
import ColmezArithmetic.GoodPoweredTransfer
import ColmezArithmetic.GoodReadingPrincipalMatrices

/-!
# Recovering the CM frame comparison for the translated section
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


open Local.Good Local.Ordinary

set_option maxHeartbeats 500000 in
omit [IsGalois ℚ K] in
theorem localCMCell_of_extended (hξ : complexPlace p ι ξ = σ₀)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hi : P.IntegralOpen p ι P.k)
    (β : 𝓞 a.F) {V : MvPowerSeries I ℂ}
    (hv : ExtendedCell ξ (s.modelParameters M B p ι e) (B.C.integralOrigin p ι).affine.universal
      (fun w => P.value (diagonal (s.bottomScalar β) (P.argument e w)) P.k) V) :
    s.LocalCMCell M B p ι e ξ β V := by
  obtain ⟨F,hF,_⟩ := P.value_taylor e (P.inside_complex p ι ξ hξ hi)
  have hn := hF.normalize
  rw [P.argument_zero,P.value_zero,inv_one] at hn
  refine ⟨normalized F,P.polarization p ι e ξ hξ hj hi hF,?_⟩
  apply hv.read _ _ _ _ _ (B.C.integralOrigin p ι).affine.universal_based
  rw [← (s.bottom_action_values M B p ι e β).1]
  have ht := hn.scale (scalars ξ.symm.toRingHom (s.integerAction M B p ι e (s.bottomScalar β)))
  simp only [P.action_input p ι e ξ hξ,one_mul] at ht
  exact ht


end Colmez.ChosenBottom.Stage.PrincipalFrames
