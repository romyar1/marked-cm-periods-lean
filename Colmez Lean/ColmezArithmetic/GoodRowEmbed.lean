import ColmezArithmetic.GoodTeich

/-!
# Enumerating the disjoint Frobenius rows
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
open Local.Good MvPowerSeries

variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L) (i : I)

omit [IsGalois ℚ K] in
/-- The disjoint residue rows account for at least as many marked
axes of the factor as there are row coordinates. -/
theorem row_embedding :
    ∃ κ : s.RowCoordinates M B p ι e i → I, Function.Injective κ ∧
      ∀ y, s.rowUnit M B p ι e i 1 (κ y) = 1 := by
  let f (t : Fin (s.rowHeight M B p ι e i)) :=
    (Fintype.equivFinOfCardEq (show Fintype.card (↥(s.frobeniusRow M B p ι e i t.val)) =
      s.rowSize M B p ι e i t by rw [Fintype.card_coe]; rfl)).symm
  refine ⟨fun y => (f y.1 y.2).val,?_,?_⟩
  · rintro ⟨t,n⟩ ⟨w,m⟩ he
    change (f t n).val = (f w m).val at he
    have htw : t = w := s.row_unique M B p ι e i (f t n).property
      (he.symm ▸ (f w m).property)
    subst w
    have hnm := (f t).injective (Subtype.ext he)
    subst m
    rfl
  · rintro ⟨t,n⟩
    exact (s.rowUnit_value M B p ι e i 1 t _ (f t n).property).trans (one_pow _)
end Colmez.ChosenBottom.Stage
