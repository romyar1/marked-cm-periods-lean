import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.Ring

/-!
# The cost of imposing linear congruences on a list of directions

Section 8, proof of `lem:schur`. In a valuation ring a functional on a
nonempty finite list of vectors can be made divisible by `p` by one change
of directions of determinant `p`. Multiple constraints compose. This costs
one factor of `p` per functional per column, independently of the column
height. There is no discreteness or Noetherian hypothesis on the ring.
-/

open Finset Matrix

namespace Colmez.MatrixPivot

variable {R I E U : Type*} [CommRing R] [Fintype I]

section Pivot

variable [Nonempty I] [PreValuationRing R]

/-- Choose a pivot whose value divides every entry, allowing zero vectors. -/
theorem exists_pivot (x : I → R) : ∃ k, ∀ i, x k ∣ x i := by
  classical
  suffices ∀ s : Finset I, ∃ k, ∀ i ∈ s, x k ∣ x i by
    obtain ⟨k, hk⟩ := this univ
    exact ⟨k, fun i ↦ hk i (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k, hk⟩ := ih
    rcases ValuationRing.dvd_total (x a) (x k) with h | h
    · refine ⟨a, ?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact dvd_refl _
      · exact h.trans (hk i hi)
    · refine ⟨k, ?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact h
      · exact hk i hi

variable [DecidableEq I]

/-- One row operation suffices. Extra divisibility is harmless, so even for
the zero functional we can arrange that the determinant equals `p` exactly. -/
theorem impose_one (p : R) (x : I → R) :
    ∃ T : Matrix I I R, T.det = p ∧ ∀ j, p ∣ (x ᵥ* T) j := by
  obtain ⟨k, hk⟩ := exists_pivot x
  let c : I → R := fun j ↦ if j = k then p else -(hk j).choose
  let T := (1 : Matrix I I R).updateRow k c
  refine ⟨T, ?_, ?_⟩
  · have hc : (∑ j, c j • (1 : Matrix I I R) j) = c := by
      ext i
      simp [Finset.sum_apply, Matrix.one_apply]
    have hd := det_updateRow_sum (1 : Matrix I I R) k c
    rw [hc, det_one, smul_eq_mul, mul_one] at hd
    exact hd.trans (by simp [c])
  · intro j
    have he : (x ᵥ* T) j = x k * c j + (x j - x k * (1 : Matrix I I R) k j) := by
      change (∑ i, x i * T i j) = _
      rw [← add_sum_erase _ _ (mem_univ k)]
      have hrest : ∑ i ∈ univ.erase k, x i * T i j =
          ∑ i ∈ univ.erase k, x i * (1 : Matrix I I R) i j := by
        apply sum_congr rfl
        intro i hi
        rw [show T i = (1 : Matrix I I R) i from updateRow_ne (mem_erase.mp hi).1]
      rw [hrest, sum_erase_eq_sub (mem_univ k)]
      simp [T, Matrix.one_apply]
    rw [he, Matrix.one_apply]
    by_cases hj : j = k
    · subst j
      simp [c]
    · have hkneq : (if k = j then (1 : R) else 0) = 0 := by simp [Ne.symm hj]
      rw [hkneq, mul_zero, sub_zero]
      have hc : c j = -(hk j).choose := by simp [c, hj]
      rw [hc, mul_neg, ← (hk j).choose_spec, neg_add_cancel]
      exact dvd_zero _

/-- Successive pivot operations preserve earlier congruences. -/
theorem impose (p : R) (s : Finset E) (x : E → I → R) :
    ∃ T : Matrix I I R, T.det = p ^ s.card ∧ ∀ e ∈ s, ∀ j, p ∣ (x e ᵥ* T) j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert e s he ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨B, hB, hb⟩ := impose_one p (x e ᵥ* A)
    refine ⟨A * B, ?_, ?_⟩
    · rw [det_mul, hA, hB, card_insert_of_notMem he, pow_succ]
    · intro f hf j
      rw [← vecMul_vecMul]
      rcases mem_insert.mp hf with rfl | hf
      · exact hb j
      · exact dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (ha f hf i) _

/-- Apply the pivot argument to the Frobenius pairings on one target list.
The input matrix `Z` has the original target directions as its columns. -/
theorem impose_on_columns [Fintype U] (p : ℕ) (s : Finset E) (h : E → ℕ)
    (y : E → U → R) (Z : Matrix U I R) :
    ∃ T : Matrix I I R, T.det = (p : R) ^ s.card ∧
      ∀ e ∈ s, ∀ j, (p : R) ∣ ∑ u, y e u ^ p ^ h e * (Z * T) u j := by
  let f : E → U → R := fun e u ↦ y e u ^ p ^ h e
  obtain ⟨T, hdet, hT⟩ := impose (p : R) s (fun e ↦ f e ᵥ* Z)
  refine ⟨T, hdet, ?_⟩
  intro e he j
  have hv := hT e he j
  rw [vecMul_vecMul] at hv
  exact hv

end Pivot

section Alternation

variable {L C : Type*} [Fintype C]

/-- The columns are indexed by `C`. Every column uses one list `list c`, and
the type `J l` of positions in that list can have a different size for every
`l`. The dependence on list heights disappears from the exponent. -/
theorem column_product (J : L → Type*) [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)]
    (list : C → L) (A : ∀ c, Matrix (J (list c)) (J (list c)) R)
    (T : ∀ l, Matrix (J l) (J l) R) (p : R) (n : ℕ) (hT : ∀ l, (T l).det = p ^ n) :
    (∏ c, (A c * T (list c)).det) = (∏ c, (A c).det) * p ^ (n * Fintype.card C) := by
  simp only [det_mul, hT, prod_mul_distrib, prod_const, card_univ, pow_mul]

/-- Simultaneously choose the changes for all lists at one target. Each list
satisfies every kept condition. For every choice of output matrices, the
product of the transformed minors has the exact common factor
`p ^ (number of kept exits × number of columns)`. -/
theorem impose_with_column_cost [PreValuationRing R] [Fintype U]
    (J : L → Type*) [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)] [∀ l, Nonempty (J l)]
    (list : C → L) (p : ℕ) (s : Finset E) (h : E → ℕ) (y : E → U → R)
    (Z : ∀ l, Matrix U (J l) R) :
    ∃ T : ∀ l, Matrix (J l) (J l) R,
      (∀ l, (T l).det = (p : R) ^ s.card) ∧
      (∀ l e, e ∈ s → ∀ j, (p : R) ∣ ∑ u, y e u ^ p ^ h e * (Z l * T l) u j) ∧
      ∀ A : ∀ c, Matrix (J (list c)) (J (list c)) R,
        (∏ c, (A c * T (list c)).det) =
          (∏ c, (A c).det) * (p : R) ^ (s.card * Fintype.card C) := by
  let T := fun l ↦ (impose_on_columns p s h y (Z l)).choose
  have ht (l : L) : (T l).det = (p : R) ^ s.card :=
    (impose_on_columns p s h y (Z l)).choose_spec.1
  exact ⟨T, ht, fun l ↦ (impose_on_columns p s h y (Z l)).choose_spec.2,
    fun A ↦ column_product J list A T p s.card ht⟩

end Alternation

end Colmez.MatrixPivot
