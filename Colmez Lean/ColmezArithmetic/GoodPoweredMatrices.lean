import ColmezArithmetic.GoodReadingAnalyticMatrices
import ColmezArithmetic.GoodPoweredFrame

/-!
# The nonterminal chain with arbitrary powers of the principal frame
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

/-- The integral algebraic sections for one edge are read in the same
tensor power of the principal line. The degree may vary between edges. -/
def PoweredMatrices (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    ∃ (ξ : ℂ ≃+* ℂ_[p.val]) (i : P.I), complexPlace p ι ξ = σ₀ ∧ P.IntegralOpen p ι i ∧
      ∀ r, ∃ N : ℕ, ∀ j, AnalyticMatrix ξ (fun w => P.point (P.argument e w))
        (fun w => ((P.value 0 i)⁻¹ * P.value (P.argument e w) i) ^ N)
        (ofHom (integralAt p ι)) ((d.L r).F j)

theorem powered_of_analytic {z : PadicAlgCl p.val} (hm : P.AnalyticMatrices p ι l D₀ z) :
    P.PoweredMatrices p ι l D₀ z := by
  obtain ⟨d,e,hs,ξ,i,hξ,hi,hmat⟩ := hm
  exact ⟨d,e,hs,ξ,i,hξ,hi,fun r => ⟨1,by simpa only [pow_one] using hmat r⟩⟩

set_option maxHeartbeats 500000 in
theorem readingLocalExpansion_of_powered
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {z : PadicAlgCl p.val} (hm : P.PoweredMatrices p ι l D₀ z) :
    s.ReadingLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hs,ξ,i,hξ,hi,hmat⟩ := hm
  obtain ⟨F,hF,_⟩ := P.value_taylor e (P.inside_complex p ι ξ hξ hi)
  have hn := hF.normalize
  rw [P.argument_zero] at hn
  refine ⟨d,e,hs,fun r => ?_⟩
  obtain ⟨N,hN⟩ := hmat r
  refine ⟨ξ,(normalized F)^N,(P.polarization p ι e ξ hξ hj hi hF).pow N,fun j => ?_⟩
  exact (hN j).read (B.C.integralOrigin p ι).affine.universal_based
    (P.represents p ι e ξ hξ) (hn.power N)

end Colmez.ChosenBottom.Stage.PrincipalFrames
