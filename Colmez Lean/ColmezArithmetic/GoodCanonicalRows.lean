import ColmezArithmetic.GoodLocalRows
import ColmezArithmetic.GoodWildInput
import ColmezArithmetic.GoodUnramifiedChart

/-!
# Smooth rows indexed by the actual residue embeddings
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
open Local.Good Local.Ordinary MvPowerSeries Tate.LeadingCoefficient

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val)

/-- Number the local factor from the residue embedding of axis i.
Both its height and its dimensions are computed from the finite place. -/
abbrev RowCoordinates (i : I) := Coord (s.rowHeight M B p ι e i) (s.rowSize M B p ι e i)

omit [IsGalois ℚ K] in
theorem rowParameters_of_canonical
    (h : ∀ i, ∃ (D : s.RowCoordinates M B p ι e i → MvPowerSeries I ℂ_[p.val])
        (v u : I → ℂ_[p.val]) (ζ : ℂ_[p.val]),
      RowChart P i (s.rowRamification M B p ι e i) (s.rowSize M B p ι e i)
        (s.initialRow M B p ι e i) D v u ζ) :
    s.RowParameters M B p ι e P := by
  intro i
  obtain ⟨D,v,u,ζ,hD⟩ := h i
  exact ⟨_,_,_,_,D,v,u,ζ,rfl,s.row_counts M B p ι e i,hD⟩

omit [IsGalois ℚ K] in
theorem unramifiedParameters_of_canonical
    (h : ∀ i, UnramifiedAxis P i (s.rowSize M B p ι e i) (s.initialRow M B p ι e i)) :
    s.UnramifiedParameters M B p ι e P :=
  fun i => ⟨_,_,_,s.row_counts M B p ι e i,h i⟩
end Colmez.ChosenBottom.Stage
