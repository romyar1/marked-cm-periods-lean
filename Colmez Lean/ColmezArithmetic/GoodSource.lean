import ColmezArithmetic.GoodSmooth
import ColmezArithmetic.GoodUnscaled

/-!
# From an unscaled smooth frame and original translates to the good-prime estimate
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Fixed Local.Ordinary MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val)

/-- Smooth functions in the Lie chart, before choosing integral directions.
The condition at the Cartier radius concerns only the individual parameters. -/
def SmoothCartierData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (A : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e A U ∧ (∀ j, SmoothMatrix A U (L.F j)) ∧
    ∀ t : I → ℂ_[p.val], (∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) →
      ∀ i, Integral (rescale t (A.u i))

omit [IsGalois ℚ K] [DecidableEq I] in
theorem cartierData_of_smooth (h : s.SmoothCartierData M B p ι e L) :
    s.CartierData M B p ι e L := by
  obtain ⟨T,hT,A,U,hU,hV,hr⟩ := h
  obtain ⟨t,ht⟩ := s.exists_Cartier_scales M B p ι e
  exact ⟨t,rescale t U,ht,s.cartierFrame_of_smooth M B p ι e (hr t ht) hU,
    fun j => (hV j).scale (hr t ht)⟩
end Colmez.ChosenBottom.Stage
