import ColmezArithmetic.RankSignFrame

/-!
# Signatures along the entire lower row

In column `r` the left block is positive, and the negative indices
of the original tail are precisely `r + 2j + 1` below `m`. Each
adjoined block is positive.
-/
open New New.Exchange Fintype Matrix
namespace Colmez.RankChain

private theorem negative_entry (r i : ℕ) :
    entrySign 0 r i = -1 ↔ r ≤ i ∧ (i - r) % 2 = 1 := by
  have h (j : ℕ) : (-1 : ℤˣ)^j = -1 ↔ j % 2 = 1 := by
    rw [← Nat.odd_iff, ← Units.val_inj, Units.val_pow_eq_pow_val]
    exact neg_one_pow_eq_neg_one_iff_odd (R := ℤ) (by decide)
  rw [entrySign, h]
  omega

theorem tail_count_at (m r : ℕ) :
    negCount (fun i : Fin m ↦ entrySign 0 r i.val) = (m - r) / 2 := by
  let e : {i : Fin m // entrySign 0 r i.val = -1} ≃ Fin ((m - r) / 2) :=
    { toFun := fun i ↦ ⟨(i.val.val - r) / 2, by have := (negative_entry _ _).mp i.prop; omega⟩
      invFun := fun j ↦ ⟨⟨r + 2 * j.val + 1, by omega⟩, (negative_entry _ _).mpr (by simp only; omega)⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have := (negative_entry _ _).mp i.prop
        simp
        omega))
      right_inv := fun j ↦ Fin.ext (by simp; omega) }
  exact (card_congr e).trans (card_fin _)

theorem lower_count (T : Type) [Fintype T] (k m r : ℕ) :
    negCount (rowSign T (label (k := k) (M := m)) 0 r) = (m - r) / 2 := by
  have he : (fun i : Start k m ↦ entrySign 0 r (label i)) =
      (1 : Fin (k-1) → ℤˣ) ⊕ᵥ (fun i : Fin m ↦ entrySign 0 r i.val) := by
    funext x
    cases x <;> simp [entrySign, label]
  rw [row_count, he, negCount_sumElim, negCount_one, zero_add, tail_count_at]

end Colmez.RankChain
