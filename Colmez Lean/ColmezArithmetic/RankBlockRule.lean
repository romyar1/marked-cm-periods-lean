import ColmezArithmetic.RankInsertion
import Lib.DiscreteSeries.Theta.BlockRule

/-!
# Real block matching for each edge

The absolute coordinates prove that exactly the new doubled block
is added. Injectivity of the raw entries identifies common shifted
entries, so the sign calculation applies to the actual block rule.
-/

noncomputable section

open New Fintype

namespace Colmez.RankChain

variable {B T : Type} [Fintype B] [Fintype T]
    {o H M i q j l : ℕ} {u : B → ℕ} {L : B → ℤ} {s : Column B T l → ℤˣ}

theorem Insertion.entries (hi : Insertion u q i l j s) (L : B → ℤ) (o H : ℕ) :
    Finset.univ.image (fun x : Column B T (l+1) ↦ raw L o H (coord i (l+1) x) - center o H j) =
    Finset.univ.image (fun x : Column B T l ↦ raw L o H (coord q l x) - center o H j) ∪
      doubledBlock (card T) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    rcases (hi.union _).mp (coord_bound i (l+1) y) with ha | ⟨t, ht⟩
    · obtain ⟨x, hx⟩ := coord_exists q l _ ha
      exact .inl ⟨x, by rw [hx]⟩
    · right
      rw [ht, raw, add_sub_cancel_left]
      exact offset_mem t
  · rintro (⟨x, rfl⟩ | hz)
    · obtain ⟨y, hy⟩ := coord_exists i (l+1) _ ((hi.union _).mpr (.inl (coord_bound q l x)))
      exact ⟨y, by rw [hy]⟩
    · obtain ⟨t, rfl⟩ := offset_exists (T := T) hz
      obtain ⟨y, hy⟩ := coord_exists i (l+1) (.inr (j, t)) ((hi.union _).mpr (.inr ⟨t, rfl⟩))
      exact ⟨y, by rw [hy, raw, add_sub_cancel_left]⟩

omit [Fintype B] in
theorem Insertion.common (hi : Insertion u q i l j s) (h : InitialList u L o H M)
    (ht : card T < H) (hl : i+l < M) (x : Column B T l) (y : Column B T (l+1))
    (he : raw L o H (coord q l x) - center o H j =
      raw L o H (coord i (l+1) y) - center o H j) :
    (0 < raw L o H (coord q l x) - center o H j → s x = rowSign T u i (l+1) y) ∧
    (raw L o H (coord q l x) - center o H j < 0 → s x = -rowSign T u i (l+1) y) := by
  have hx : occurs i (l+1) (coord q l x) := (hi.union _).mpr (.inl (coord_bound q l x))
  have ha := h.raw_inj ht (by omega) hx (coord_bound i (l+1) y) (by omega)
  rw [row_coord, ← ha]
  exact hi.sign h ht hl x

/-- The full Axiom Math block rule for either insertion. -/
theorem Insertion.block_rule (hi : Insertion u q i l j s) (h : InitialList u L o H M)
    (hB : Odd (card B)) (hT : Odd (card T)) (hl : i+l < M)
    (hg : 500 * (card (Column B T l) + card (Column B T (l+1))) ^ 3 + card T < H) :
    IsBlockRule (weight o H j (card (Column B T l))) (weight o H j (card (Column B T (l+1))))
      (toHCParam s (listAt L o H q l))
      (toHCParam (rowSign T u i (l+1)) (listAt L o H i (l+1))) := by
  have hcard : card (Column B T (l+1)) = card (Column B T l) + card T := by
    rw [column_card, column_card, Nat.succ_mul, add_assoc]
  have hleft := shifted_list (L := L) (B := B) (T := T) hB hT o H j q l (l+1) (.inl rfl)
  have hright := shifted_list (L := L) (B := B) (T := T) hB hT o H j i (l+1) l (.inr rfl)
  refine ⟨h.hasGap hB hT (hi.smaller hl) hg hi.sign_ne,
    h.hasGap hB hT (by omega) hg (fun _ _ hh ↦ hh), ?_, ?_, ?_, ?_⟩
  · intro _
    rw [show card (Column B T (l+1)) - card (Column B T l) = card T by omega]
    unfold toHCParam
    rw [funext hleft, funext hright]
    exact hi.entries L o H
  · have := Nat.odd_iff.mp hT
    intro hle
    omega
  · intro x y he hp
    unfold toHCParam at he hp
    rw [hleft, hright] at he
    rw [hleft] at hp
    exact (hi.common h (by omega) hl x y he).1 hp
  · intro x y he hn
    unfold toHCParam at he hn
    rw [hleft, hright] at he
    rw [hleft] at hn
    exact (hi.common h (by omega) hl x y he).2 hn

/-- A single final-rank inequality suffices for all earlier edges. -/
theorem gap_all (B T : Type) [Fintype B] [Fintype T]
    (hg : 500 * (2 * (card B + M * card T)) ^ 3 + card T < H) (hl : l < M) :
    500 * (card (Column B T l) + card (Column B T (l+1))) ^ 3 + card T < H := by
  apply lt_of_le_of_lt _ hg
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) _
  rw [column_card, column_card]
  have := Nat.mul_le_mul_right (card T) hl.le
  have := Nat.mul_le_mul_right (card T) (show l+1 ≤ M from hl)
  omega

end Colmez.RankChain
