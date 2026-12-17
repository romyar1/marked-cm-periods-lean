import ColmezArithmetic.GoodReadingPrincipalFrame
import ColmezArithmetic.GoodBottomValues

/-!
# Identification of the complex CM actions on the marked axes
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

include P in
omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem action_value (hξ : complexPlace p ι ξ = σ₀) (z : 𝓞 s.L) (i : I) :
    scalars ξ.symm.toRingHom (s.integerAction M B p ι e z) i = Φ (e i) (z : s.L) := by
  change complexPlace p ι ξ (B.φ (s.label M (e i) (z : s.L))) = _
  rw [hξ,P.marked]
  exact AlgHom.congr_fun (s.label_spec M (e i)) _

omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem action_input (hξ : complexPlace p ι ξ = σ₀) (z : 𝓞 s.L) (v : I → ℂ) :
    P.argument e (scalars ξ.symm.toRingHom (s.integerAction M B p ι e z) * v) =
      diagonal z (P.argument e v) := by
  funext k
  rw [diagonal_apply]
  simp only [argument,input,scaled,Function.comp_apply,Pi.mul_apply,
    P.action_value p ι e ξ hξ,Equiv.apply_symm_apply]
  ring

omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem argument_add (v w : I → ℂ) :
    P.argument e (v+w) = P.argument e v + P.argument e w := by
  funext k
  simp [argument,input,scaled,mul_add]

omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem trace_input (hξ : complexPlace p ι ξ = σ₀) (v : I → ℂ) :
    P.argument e (scalars ξ.symm.toRingHom
      (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data)) * v) =
      diagonal s.traceScalar (P.argument e v) := by
  rw [← (s.bottom_action_values M B p ι e _).1]
  exact P.action_input p ι e ξ hξ s.traceScalar v

end Colmez.ChosenBottom.Stage.PrincipalFrames
