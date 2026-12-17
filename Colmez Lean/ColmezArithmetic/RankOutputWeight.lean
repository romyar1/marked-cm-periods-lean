import ColmezArithmetic.RankOutput

/-!
# The three parts of the terminal Harish-Chandra list

Compute the original consecutive segment, the isolated tail entries,
and the consecutive blocks inserted between those entries. Positions
are numbered from zero.
-/

noncomputable section
open New Finset

namespace Colmez.Arch.Restriction
variable {I : Type} [DecidableEq I] (d : Restriction I) (hg : d.Grid)
include hg

omit hg [DecidableEq I] in
theorem rank_pos (j : ℕ) : 1 ≤ d.rank j := by
  have := d.hK
  unfold rank k
  omega

variable [Fintype I]

theorem hc_start (i : I) {p : ℕ} (hp : p+1 < d.k) :
    hcParameter d.output d.twist (d.rank d.m - 1) i p = (d.k : ℤ) - 2 - 2 * p := by
  have h (j : ℕ) : p+1 < d.rank j := hp.trans_le (Nat.le_add_right _ _)
  have hs := d.output_sum hg i p 0 1 (fun j _ ↦ iff_of_true (by have := h j; omega) (Nat.zero_le _))
    fun j _ ↦ by
      have he : d.rank j = d.k ↔ j = 0 := by
        have hz : d.rank 0 = d.k := by simp [rank]
        exact (d.rank_strict hg).injective.eq_iff' hz
      rw [and_iff_left (h j), Ne, he]
      omega
  have hm : 1 ≤ d.m := card_pos.mpr ⟨_, d.start⟩
  rw [hcParameter, diagramWeight_apply, hs, ite_eq_left hp, Nat.sub_zero,
    Nat.cast_sub (d.rank_pos d.m)]
  simp only [b, first, twist, rank, k, Nat.cast_add, Nat.cast_mul, Nat.cast_sub d.hV,
    Nat.cast_sub d.hfirst, Nat.cast_sub hm]
  push_cast
  ring

theorem hc_tail (i : I) {r : ℕ} (hr : r < d.m) :
    hcParameter d.output d.twist (d.rank d.m - 1) i (d.rank r - 1) =
      -2 * (↑(d.o + (2*r+2)*d.H) : ℤ) := by
  have h0 : d.k ≤ d.rank r := Nat.le_add_right _ _
  have h1 := d.rank_pos r
  have hs := d.output_sum hg i (d.rank r - 1) r (r+1) (fun j _ ↦ by
      rw [← (d.rank_strict hg).le_iff_le (a := r) (b := j)]; omega)
    fun j _ ↦ by
      have he : r < j ↔ d.rank r < d.rank j := (d.rank_strict hg).lt_iff_lt.symm
      omega
  rw [hcParameter, diagramWeight_apply, hs, ite_eq_right (by omega : ¬ d.rank r - 1 + 1 < d.k),
    Nat.cast_sub (d.rank_pos d.m), Nat.cast_sub h1]
  simp only [b, twist, rank, k, Nat.cast_add, Nat.cast_mul, Nat.cast_sub d.hV,
    Nat.cast_sub hr.le, Nat.cast_sub (show r+1 ≤ d.m from hr)]
  push_cast
  ring

theorem hc_block (i : I) {r a : ℕ} (hr : r < d.m) (ha : a+1 < 2*d.V) :
    hcParameter d.output d.twist (d.rank d.m - 1) i (d.rank r + a) =
      -2 * (↑(d.o + (2*(r+1)+1)*d.H) : ℤ) + ((↑(2*d.V) : ℤ) - 2 - 2 * a) := by
  have h0 : d.k ≤ d.rank r := Nat.le_add_right _ _
  have h1 : d.rank r + a + 1 < d.rank (r+1) := by
    simp only [rank, Nat.add_mul, one_mul]; omega
  have h (j : ℕ) : (r+1 ≤ j → d.rank r + a + 1 < d.rank j) ∧
      (¬r+1 ≤ j → d.rank j ≤ d.rank r) :=
    ⟨fun h ↦ h1.trans_le ((d.rank_strict hg).monotone h),
      fun h ↦ (d.rank_strict hg).monotone (by omega)⟩
  have hs := d.output_sum hg i (d.rank r + a) (r+1) (r+1)
    (fun j _ ↦ by have := h j; omega) (fun j _ ↦ by have := h j; omega)
  rw [hcParameter, diagramWeight_apply, hs, ite_eq_right (by omega : ¬ d.rank r + a + 1 < d.k),
    Nat.cast_sub (d.rank_pos d.m)]
  simp only [b, twist, rank, k, Nat.cast_add, Nat.cast_mul, Nat.cast_sub d.hV,
    Nat.cast_sub (show r+1 ≤ d.m from hr)]
  push_cast
  ring

end Colmez.Arch.Restriction
