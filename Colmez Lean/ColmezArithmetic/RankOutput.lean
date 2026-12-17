import ColmezArithmetic.ArchGeometry
import Lib.GLn.SchurModule.SchurOrthogonality

/-!
# The compact output weight in the prescribed order

After restriction, a column at each grid height is kept or shortened
by one. Counting the grid heights above a position gives the partial
row sums in the Harish-Chandra parameter. The shortened singletons
have height zero and contribute to none of these sums.
-/

noncomputable section
open New Finset

namespace Colmez.Arch.Restriction
variable {I : Type} [DecidableEq I] (d : Restriction I) (hg : d.Grid)
include hg

omit [DecidableEq I] in
theorem below_end {j : ℕ} (hj : j < d.m) : d.rank j < d.rank d.m - 1 := by
  have h := (d.rank_strict hg).monotone (show j + 1 ≤ d.m from hj)
  rw [rank, Nat.add_mul, one_mul] at h
  have := hg.1
  unfold rank at *
  omega

omit [DecidableEq I] in
theorem count_above (s : Finset ℕ) (b : ℕ) (hs : s ⊆ d.heights)
    (he : ∀ j < d.m, d.rank j ∈ s ↔ b ≤ j) : s.card = d.m - b := by
  have h : s = (Ico b d.m).image d.rank := by
    ext u
    constructor
    · intro hu
      obtain ⟨j,hj,rfl⟩ := (hg.2 u).mp (hs hu)
      exact mem_image.mpr ⟨_, mem_Ico.mpr ⟨(he j hj).mp hu, hj⟩, rfl⟩
    · intro hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact (he j (mem_Ico.mp hj).2).mpr (mem_Ico.mp hj).1
  rw [h, card_image_of_injective _ (d.rank_strict hg).injective, Nat.card_Ico]

/-- The two cutoffs count the kept and the shortened grid columns.
Only the first height has a separate shortening multiplicity. -/
theorem output_sum (i : I) (p b c : ℕ)
    (hb : ∀ j < d.m, p < d.rank j ↔ b ≤ j)
    (hc : ∀ j < d.m, d.rank j ≠ d.k ∧ p+1 < d.rank j ↔ c ≤ j) :
    (∑ h ∈ Ioo p (d.rank d.m - 1), d.output i h) =
      (d.m - b) * d.b + ((if p+1 < d.k then d.first else 0) + (d.m - c) * d.b) := by
  let N := d.rank d.m - 1
  have hN : d.k < N := by
    have hm : 0 < d.m := card_pos.mpr ⟨d.k, d.start⟩
    simpa [N, rank] using d.below_end hg hm
  have hshift : (∑ h ∈ Ioo p N, d.shorten i (h+1)) =
      ∑ h ∈ Ioo (p+1) (N+1), d.shorten i h := by
    refine sum_bij (fun h _ ↦ h+1) (fun h hh ↦ ?_) (fun _ _ _ _ he ↦ by omega)
      (fun h hh ↦ ?_) (fun _ _ ↦ rfl)
    · simpa only [mem_Ioo, Nat.add_lt_add_iff_right] using hh
    · rw [mem_Ioo] at hh
      exact ⟨h-1, mem_Ioo.mpr (by omega), by omega⟩
  have h₁ : (Ioo p N ∩ d.heights).card = d.m - b := by
    refine d.count_above hg _ b inter_subset_right fun j hj ↦ ?_
    have hh : d.rank j ∈ d.heights := (hg.2 _).mpr ⟨j, hj, rfl⟩
    simp [mem_Ioo, hh, hb j hj, show d.rank j < N from d.below_end hg hj]
  have h₂ : (Ioo (p+1) (N+1) ∩ d.heights.erase d.k).card = d.m - c := by
    refine d.count_above hg _ c (inter_subset_right.trans (erase_subset _ _)) fun j hj ↦ ?_
    have hh : d.rank j ∈ d.heights := (hg.2 _).mpr ⟨j, hj, rfl⟩
    have hn : d.rank j < N := d.below_end hg hj
    simp only [mem_inter, mem_Ioo, mem_erase, hh, and_true, Nat.lt_succ_of_lt hn]
    exact and_comm.trans (hc j hj)
  have hsing : 1 ∉ Ioo (p+1) (N+1) := by simp
  have hfirst : d.k ∈ Ioo (p+1) (N+1) ↔ p+1 < d.k := by simp [Nat.lt_succ_of_lt hN]
  change (∑ h ∈ Ioo p N, (d.keep i h + d.shorten i (h+1))) = _
  rw [sum_add_distrib, hshift]
  simp only [keep, shorten, sum_add_distrib, sum_ite_eq', ite_eq_right hsing, zero_add,
    hfirst, sum_ite_mem, sum_const, smul_eq_mul, h₁, h₂]

end Colmez.Arch.Restriction
