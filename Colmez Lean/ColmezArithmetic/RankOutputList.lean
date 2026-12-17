import ColmezArithmetic.RankOutputWeight
import ColmezArithmetic.RankInitial

/-!
# Identification of the terminal list with the output of branching

At the terminal rank the common parity shift vanishes. Each coordinate
of the lower chain occurs at a specified position of the doubled
Harish-Chandra parameter of the diagram after restriction.
-/

noncomputable section

open New Fintype
namespace Colmez.RankChain

variable {I T : Type} [DecidableEq I] [Fintype T]
    (d : Arch.Restriction I) (hg : d.Grid) {k M : ℕ}

omit [DecidableEq I] in
theorem terminal_card (hk : k = d.k) (hm : M = d.m) (ht : card T + 1 = 2 * d.V) :
    card (Column (Start k M) T M) = d.rank d.m - 1 := by
  have h : 0 < d.k := Nat.mul_pos two_pos d.hK
  rw [column_card, start_card, hk, hm, Arch.Restriction.rank, ← ht, Nat.mul_add, Nat.mul_one]
  omega

variable [Fintype I]

include hg in
theorem output_parameter (hk : k = d.k) (hm : M = d.m) (ht : card T + 1 = 2 * d.V)
    (he : Even M) (ho : k ≤ 2 * d.o) (hH : card T < d.H) :
    IsHCParam d.output d.twist
      (fun _ : I ↦ listAt (B := Start k M) (T := T) (initial d.o d.H) d.o d.H 0 M) := by
  subst k M
  have hp : 0 < d.m := Finset.card_pos.mpr ⟨d.k, d.start⟩
  have hstart : d.k < d.rank d.m - 1 := by
    simpa [Arch.Restriction.rank] using d.below_end hg hp
  have h := initial_list (M := d.m) (H := d.H) (show Even d.k from even_iff_two_dvd.mpr
    ⟨d.K, rfl⟩) ho (by omega)
  refine fun i ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · apply coord_injective 0 d.m
    apply h.raw_inj hH (by omega : 0 + d.m ≤ d.m)
      (coord_bound 0 d.m x) (coord_bound 0 d.m y)
    simp only [listAt] at hxy
    exact sub_left_inj.mp hxy
  have hb := coord_bound 0 d.m x
  rw [terminal_card d rfl rfl ht]
  simp only [listAt, Nat.even_iff.mp he, Nat.cast_zero, sub_zero]
  rcases hcoord : coord 0 d.m x with (a | b) | ⟨j, t⟩
  · exact ⟨a.val, by omega, (d.hc_start hg i (by omega : a.val+1 < d.k)).symm⟩
  · exact ⟨d.rank b.val - 1, by have := d.below_end hg b.isLt; omega,
      (d.hc_tail hg i b.isLt).symm⟩
  rw [hcoord, occurs] at hb
  cases j with
  | zero => omega
  | succ r =>
    have hr : r < d.m := by omega
    have ha : (equivFin T t).val + 1 < 2 * d.V := by have := (equivFin T t).isLt; omega
    refine ⟨d.rank r + (equivFin T t).val, ?_, ?_⟩
    · have h₁ : d.rank r + (equivFin T t).val + 1 < d.rank (r+1) := by
        simp only [Arch.Restriction.rank, Nat.add_mul, one_mul]; omega
      have h₂ := (d.rank_strict hg).monotone (show r+1 ≤ d.m from hr)
      omega
    · rw [d.hc_block hg i hr ha, raw, center, offset]
      omega

end Colmez.RankChain
