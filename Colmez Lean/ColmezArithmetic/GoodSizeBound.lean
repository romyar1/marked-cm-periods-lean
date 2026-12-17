import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Dimension bound from the CM degree and the smooth inverse
-/

noncomputable section
namespace Colmez.Local.Good

open NumberField Module

variable {L I T k : Type} [Field L] [NumberField L] [Field k]
    [Fintype I] [DecidableEq I] [Fintype T] {n : ℕ}

theorem size_bound (e : I ≃ InfinitePlace L) (hs : 2 * n = finrank ℚ L)
    {J : Matrix T I k} {V : Matrix I T k} (h : V * J = 1) : n ≤ Fintype.card T := by
  have he := Fintype.card_congr e
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at he
  have hd := InfinitePlace.card_add_two_mul_card_eq_rank L
  have hl := (Matrix.rank_mul_le_left V J).trans (Matrix.rank_le_card_width V)
  rw [h,Matrix.rank_one] at hl
  omega

end Colmez.Local.Good
