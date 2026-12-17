import ColmezArithmetic.GoodReadingPrincipalMatrices
import ColmezArithmetic.GoodReadingCell

/-!
# A chain of translated analytic germs gives the nonterminal local expansion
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

open Local.Good Local.Ordinary Scales

variable (l : s.Levels) (D₀ : Budget a)

/-- A simultaneous expansion from the actual complex chart. The section
condition is checked analytically after clearing a prime-to-p displacement. -/
def AnalyticMatrices (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    ∃ (ξ : ℂ ≃+* ℂ_[p.val]) (i : P.I), complexPlace p ι ξ = σ₀ ∧ P.IntegralOpen p ι i ∧
      ∀ r j, AnalyticMatrix ξ (fun w => P.point (P.argument e w))
        (fun w => (P.value 0 i)⁻¹ * P.value (P.argument e w) i)
        (ofHom (integralAt p ι)) ((d.L r).F j)

set_option maxHeartbeats 500000 in
theorem matrices_of_analytic {z : PadicAlgCl p.val}
    (hm : P.AnalyticMatrices p ι l D₀ z) : P.Matrices p ι l D₀ z := by
  obtain ⟨d,e,hs,ξ,i,hξ,hi,hmat⟩ := hm
  obtain ⟨F,hF,_⟩ := P.value_taylor e (P.inside_complex p ι ξ hξ hi)
  refine ⟨d,e,hs,ξ,i,F,hξ,hi,hF,fun r j => ?_⟩
  have hn := hF.normalize
  rw [P.argument_zero] at hn
  exact (hmat r j).read (B.C.integralOrigin p ι).affine.universal_based
    (P.represents p ι e ξ hξ) hn

theorem readingLocalExpansion_of_analytic
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {z : PadicAlgCl p.val} (hm : P.AnalyticMatrices p ι l D₀ z) :
    s.ReadingLocalExpansion M B p ι l D₀ z :=
  P.readingLocalExpansion_of_matrices p ι l D₀ hj (P.matrices_of_analytic p ι l D₀ hm)

end Colmez.ChosenBottom.Stage.PrincipalFrames
