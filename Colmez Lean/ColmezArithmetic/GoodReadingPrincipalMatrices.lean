import ColmezArithmetic.GoodReadingGraphAxis
import ColmezArithmetic.GoodReadingPrincipalIdentities
import ColmezArithmetic.GoodReadingPrincipalInput

/-!
# The nonterminal local expansion from matrices in the principal theta frame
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

open Local.Ordinary Local.Good Scales

set_option maxHeartbeats 650000 in
omit [IsGalois ℚ K] in
theorem polarization (hξ : complexPlace p ι ξ = σ₀)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {i : P.I} (hi : P.IntegralOpen p ι i)
    {F : MvPowerSeries I ℂ} (hF : Taylor F (fun w => P.value (P.argument e w) i)) :
    ReadsPolarization ξ (s.modelParameters M B p ι e) (B.C.integralOrigin p ι).affine.universal
      (normalized F) (s.integerAction M B p ι e) (fun z j => s.dualValueAt M B p ι (e j) z)
      (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data)) := by
  have h₀ : F.constantCoeff ≠ 0 := by
    rw [hF.origin,P.argument_zero]
    let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    exact P.R.F.nonzero _ _ (P.inside_complex p ι ξ hξ hi)
  exact ⟨by simp [Local.FrameReading.normalized,h₀],P.formal_cube p ι e ξ hξ hi hF h₀,
    P.formal_rosati p ι e ξ hξ hi hF h₀,P.graph_for_action p ι e ξ hξ hj hi hF h₀ _ (P.trace_input p ι e ξ hξ)⟩

variable (l : s.Levels) (D₀ : Budget a)

set_option maxHeartbeats 600000 in
theorem readingLocalExpansion_of_matrices
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) {z : PadicAlgCl p.val}
    (hm : P.Matrices p ι l D₀ z) : s.ReadingLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hs,ξ,i,F,hξ,hi,hF,hmat⟩ := hm
  exact ⟨d,e,hs,fun r => ⟨ξ,normalized F,
    P.polarization p ι e ξ hξ hj hi hF,hmat r⟩⟩

end Colmez.ChosenBottom.Stage.PrincipalFrames
