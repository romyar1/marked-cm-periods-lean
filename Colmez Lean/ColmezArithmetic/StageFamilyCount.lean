import ColmezArithmetic.ArchGeometry

/-!
# Sparse column bounds for each edge of the upper chain

The two large terms are confined to heights one and k. All other
columns occur among the m heights of the rank progression. A single
weighted estimate gives both the number of columns and the number of
boxes by changing the weight of a height.
-/
noncomputable section
open Finset
namespace Colmez.Arch.Restriction

variable {I : Type} [DecidableEq I] (d : Restriction I)

theorem input_height_bound (i : I) (h : ℕ) :
    d.input i h ≤ (if h = 1 then d.singles i else 0) + (if h = d.k then d.o else 0) +
      if h ∈ d.heights then 4 * d.H else 0 := by
  have hk : d.k ∈ d.heights := d.start
  simp only [input, Pi.add_apply, shorten, keep, b, first, mem_erase]
  by_cases he : h = d.k
  · subst h
    simp only [hk, ite_true]
    split_ifs <;> omega
  · simp only [he, ite_false, and_iff_right he]
    split_ifs <;> omega

private theorem single_height_bound (N h c : ℕ) (w : ℕ → ℕ) :
    (∑ j ∈ range N, w j * (if j = h then c else 0)) ≤ w h * c := by
  by_cases hm : h < N <;> simp [mul_ite,hm]

omit [DecidableEq I] in
private theorem height_sum_bound (N W : ℕ) (w : ℕ → ℕ) (hw : ∀ h < N, w h ≤ W) :
    (∑ j ∈ range N, w j * (if j ∈ d.heights then 4 * d.H else 0)) ≤ d.m * (W * (4 * d.H)) := by
  let T := (range N).filter (· ∈ d.heights)
  have hT : T ⊆ d.heights := fun _ hj ↦ (mem_filter.mp hj).2
  simp only [mul_ite, mul_zero, ← sum_filter]
  calc
    _ ≤ ∑ _j ∈ T, W * (4 * d.H) := sum_le_sum fun j hj ↦
      Nat.mul_le_mul_right _ (hw j (mem_range.mp (mem_filter.mp hj).1))
    _ = T.card * (W * (4 * d.H)) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hT)

theorem weighted_input (i : I) (N W : ℕ) (w : ℕ → ℕ) (hw : ∀ h < N, w h ≤ W) :
    (∑ h ∈ range N, w h * d.input i h) ≤
      w 1 * d.singles i + w d.k * d.o + d.m * (W * (4 * d.H)) := by
  have he := sum_le_sum (s := range N) fun h _ ↦ Nat.mul_le_mul_left (w h) (d.input_height_bound i h)
  simp only [Nat.mul_add, sum_add_distrib] at he
  exact he.trans (Nat.add_le_add (Nat.add_le_add (single_height_bound _ _ _ _)
    (single_height_bound _ _ _ _)) (d.height_sum_bound N W w hw))

end Colmez.Arch.Restriction
