import ColmezArithmetic.GoodRecursion
import ColmezArithmetic.GoodMarked

/-!
# The predecessor equation supplies the marked chart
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
open MvPowerSeries Local.Good Local.Fixed Local.Ordinary

variable {I T : Type} [Fintype I] [Fintype T] (e : I ≃ InfinitePlace s.L)

omit [IsGalois ℚ K] in
theorem markedParameters_of_recursion {P : Parameters I T p.val}
    {A H : I → MvPowerSeries I ℂ_[p.val]}
    (ha : ∀ i, (A i).constantCoeff = 0) (he : ∀ i, (X i + H i).subst A = X i)
    (h : PredecessorLog (s.markedStep M B p ι e) H)
    (hu : ∀ j, ∃ G : MvPowerSeries I ℂ_[p.val], Integral G ∧ P.u j = G.subst A) :
    s.MarkedParameters M B p ι e P := by
  have hs := hasSubst_of_constantCoeff_zero ha
  have he' (i : I) : A i + (H i).subst A = X i := by
    simpa only [subst_add hs,subst_X hs] using he i
  refine ⟨A,H,ha,he',h.logShape ?_,hu⟩
  intro i
  have hh := congrArg constantCoeff (he' i)
  rwa [map_add,ha,zero_add,origin_subst A ha,constantCoeff_X] at hh
end Colmez.ChosenBottom.Stage
