import ColmezArithmetic.RankInitial
import Lib.DiscreteSeries.FlenstedJensen.Defs

/-!
# Logarithm of the formal degree

Order the Weyl differences by their lower endpoint. The columns
in the first segment contribute exactly log(j!), which cancels
the corresponding factor in the Weyl denominator.
-/
noncomputable section
open New Real Finset
open scoped Classical
namespace Colmez.RankChain

variable {ι α : Type} [Fintype ι] [Fintype α]

def column (p : ι → ℤ) (j : ι) : ℝ :=
  ∑ i, if p j < p i then log (((p i : ℝ) - p j) / 2) else 0

theorem column_equiv (e : ι ≃ α) (p : α → ℤ) (j : ι) :
    column (p ∘ e) j = column p (e j) :=
  Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem log_weyl {ε : ι → ℤˣ} (p : HCParam ε) :
    log (weylDimensionPoly p) = (∑ j, column p j) -
      ∑ j ∈ range (Fintype.card ι), log (j.factorial : ℝ) := by
  have hd (i : ι) (j : ι) (hj : j ∈ univ.filter (fun j ↦ p j < p i)) :
      ((p i : ℝ) - p j) / 2 ≠ 0 := by
    have h : (p j : ℝ) < p i := by exact_mod_cast (mem_filter.mp hj).2
    linarith
  have hn (i : ι) : (∏ j : ι with p j < p i, ((p i : ℝ) - p j) / 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (hd i)
  have hf (i : ℕ) (_ : i ∈ range (Fintype.card ι)) : (i.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [weylDimensionPoly, log_div (prod_ne_zero_iff.mpr (fun i _ ↦ hn i)) (prod_ne_zero_iff.mpr hf),
    log_prod (fun i _ ↦ hn i), log_prod hf]
  simp only [log_prod (hd _), sum_filter, column]
  rw [sum_comm]

theorem log_weyl_equiv {ε : ι → ℤˣ} (p : HCParam ε) (e : ι ≃ α) (q : α → ℤ)
    (he : ∀ i, p i = q (e i)) :
    log (weylDimensionPoly p) = (∑ j, column q j) -
      ∑ j ∈ range (Fintype.card α), log (j.factorial : ℝ) := by
  rw [log_weyl, Fintype.card_congr e]
  refine congrArg (· - _) (Fintype.sum_equiv e _ _ fun j ↦ ?_)
  rw [show (p : ι → ℤ) = q ∘ e from funext he, column_equiv]

private theorem log_factorial (n : ℕ) :
    (∑ i ∈ range n, log ((n : ℝ) - i)) = log (n.factorial : ℝ) := by
  rw [← prod_range_add_one_eq_factorial, Nat.cast_prod, log_prod (by intros; positivity)]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  push_cast [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
  congr 1
  ring

variable {k m o H : ℕ}

theorem column_head (hk : k ≤ 2 * o) (a : Fin (k-1)) :
    column (initial o H : Start k m → ℤ) (.inl a) = log (a.val.factorial : ℝ) := by
  rw [column, Fintype.sum_sum_type]
  have hz (i : Fin m) : ¬(initial o H : Start k m → ℤ) (.inl a) < (initial o H : Start k m → ℤ) (.inr i) := by
    simp only [initial]
    omega
  simp only [hz, ↓reduceIte, sum_const_zero, add_zero]
  rw [← log_factorial]
  let f (i : ℕ) := if i < a.val then log ((a.val : ℝ) - i) else 0
  calc
    _ = ∑ i : Fin (k-1), f i := by
      refine sum_congr rfl fun i _ ↦ ?_
      have he : (initial o H : Start k m → ℤ) (.inl a) < (initial o H : Start k m → ℤ) (.inl i) ↔ i.val < a.val := by
        simp only [initial]
        omega
      by_cases h : i.val < a.val
      · rw [ite_eq_left (he.mpr h)]
        simp only [f, h, ↓reduceIte, initial]
        push_cast
        congr 1
        ring
      · rw [ite_eq_right (mt he.mp h)]
        simp only [f, h, ↓reduceIte]
    _ = ∑ i ∈ range (k-1), f i := Fin.sum_univ_eq_sum_range f _
    _ = _ := by
      unfold f
      have he : (range (k-1)).filter (fun i ↦ i < a.val) = range a.val := by
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, he]

theorem log_weyl_initial {ε : ι → ℤˣ} (p : HCParam ε) (e : ι ≃ Start k m)
    (hp : ∀ i, p i = initial o H (e i)) (hk : k ≤ 2 * o) :
    log (weylDimensionPoly p) +
      (∑ j ∈ Ico (k-1) (k-1+m), log (j.factorial : ℝ)) =
        ∑ j : Fin m, column (initial o H : Start k m → ℤ) (.inr j) := by
  rw [log_weyl_equiv p e (initial o H) hp, start_card, Fintype.sum_sum_type]
  simp only [column_head hk]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ log (i.factorial : ℝ)),
    ← sum_range_add_sum_Ico _ (by omega : k-1 ≤ k-1+m)]
  ring

end Colmez.RankChain
