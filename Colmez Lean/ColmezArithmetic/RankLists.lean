import ColmezArithmetic.RankCoordinates
import Lib.DiscreteSeries.Theta.BlockRule

/-!
# Doubled parameters and real separation

The original entries need only be distinct even integers in the
prescribed intervals between centers. The inserted blocks consist of
all entries of the doubled consecutive block. We prove regularity,
parity and the separation of opposite signs after the parity shift.
-/

noncomputable section

open New Fintype

namespace Colmez.RankChain

variable {B T : Type} {o H M : ℕ} {u : B → ℕ} {L : B → ℤ}

/-- Twice the negative center. -/
def center (o H j : ℕ) : ℤ := -2 * (↑(o + (2*j+1)*H) : ℤ)

/-- The position of an initial entry relative to all admissible centers. -/
structure InitialList (u : B → ℕ) (L : B → ℤ) (o H M : ℕ) : Prop where
  inj : Function.Injective L
  even : ∀ b, Even (L b)
  label : ∀ b, u b ≤ M
  above : ∀ b j, j ≤ M → u b < j → center o H j + 2 * H ≤ L b
  below : ∀ b j, 0 < j → j ≤ u b → L b + 2 * H ≤ center o H j

theorem center_sep {j k : ℕ} (o H : ℕ) (h : j < k) :
    center o H k + 4 * H ≤ center o H j := by
  have := Nat.mul_le_mul_right H (show 2*j+1+2 ≤ 2*k+1 by omega)
  rw [Nat.add_mul] at this
  unfold center
  omega

variable [Fintype T]

def offset (a : T) : ℤ := (card T : ℤ) - 1 - 2 * ((equivFin T a).val : ℤ)

theorem offset_bound (a : T) : |offset a| < card T := by
  have := (equivFin T a).isLt
  rw [offset, abs_lt]
  omega

theorem offset_mem (a : T) : offset a ∈ doubledBlock (card T) :=
  Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (equivFin T a).isLt, rfl⟩

theorem offset_exists {x : ℤ} (hx : x ∈ doubledBlock (card T)) : ∃ a : T, offset a = x := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨(equivFin T).symm ⟨b, Finset.mem_range.mp hb⟩, ?_⟩
  simp [offset]

/-- Doubled entry before the common half-integral correction. -/
def raw (L : B → ℤ) (o H : ℕ) : Coord B T → ℤ
  | .inl b => L b
  | .inr (j, a) => center o H j + offset a

def listAt (L : B → ℤ) (o H i l : ℕ) (x : Column B T l) : ℤ :=
  raw L o H (coord i l x) - ↑(l % 2)

/-- On the initial block, distinct labels force a gap even if the two
entries have the same sign. -/
theorem InitialList.separate (h : InitialList u L o H M) (a b : B) (hab : u a ≠ u b) :
    4 * (H : ℤ) ≤ |L a - L b| := by
  have sep (x y : B) (hxy : u x < u y) : L y + 4 * H ≤ L x := by
    have := h.above x (u y) (h.label y) hxy
    have := h.below y (u y) (by omega) le_rfl
    omega
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have := sep a b hlt
    rw [le_abs]; omega
  · have := sep b a hgt
    rw [le_abs]; omega

theorem InitialList.block_gap (h : InitialList u L o H M) (a : B) (j : ℕ)
    (hj : 0 < j) (hj' : j ≤ M) (b : T) :
    2 * (H : ℤ) - card T < |L a - (center o H j + offset b)| := by
  have := abs_lt.mp (offset_bound b)
  rcases lt_or_ge (u a) j with hlt | hge
  · have := h.above a j hj' hlt
    rw [lt_abs]; omega
  · have := h.below a j hj hge
    rw [lt_abs]; omega

theorem InitialList.raw_inj (h : InitialList u L o H M) (ht : card T < H)
    {i l : ℕ} (hl : i + l ≤ M) {a b : Coord B T} (ha : occurs i l a) (hb : occurs i l b)
    (he : raw L o H a = raw L o H b) : a = b := by
  rcases a with a | ⟨j, a⟩ <;> rcases b with b | ⟨k, b⟩ <;> simp only [occurs, raw] at ha hb he
  · exact congrArg Sum.inl (h.inj he)
  · have := h.block_gap a k (by omega) (by omega) b
    rw [he, sub_self, abs_zero] at this; omega
  · have := h.block_gap b j (by omega) (by omega) a
    rw [← he, sub_self, abs_zero] at this; omega
  · have hj : j = k := by
      have := abs_lt.mp (offset_bound a)
      have := abs_lt.mp (offset_bound b)
      rcases lt_trichotomy j k with hlt | heq | hgt
      · have := center_sep o H hlt
        omega
      · exact heq
      · have := center_sep o H hgt
        omega
    subst k
    have hab : a = b := by
      apply (equivFin T).injective
      apply Fin.ext
      unfold offset at he
      omega
    rw [hab]

theorem InitialList.raw_gap (h : InitialList u L o H M) {i l : ℕ} (hl : i+l ≤ M)
    {a b : Coord B T} (ha : occurs i l a) (hb : occurs i l b)
    (hs : coordSign u i l a ≠ coordSign u i l b) :
    2 * (H : ℤ) - card T ≤ |raw L o H a - raw L o H b| := by
  rcases a with a | ⟨j, a⟩ <;> rcases b with b | ⟨k, b⟩ <;>
    simp only [occurs, raw, coordSign, Sum.elim_inl, Sum.elim_inr] at ha hb hs ⊢
  · have := h.separate a b (fun he ↦ hs (congrArg (entrySign i l) he))
    omega
  · exact (h.block_gap a k (by omega) (by omega) b).le
  · rw [abs_sub_comm]
    exact (h.block_gap b j (by omega) (by omega) a).le
  · exact (hs rfl).elim

variable [Fintype B]

theorem column_parity (hB : Odd (card B)) (hT : Odd (card T)) (l : ℕ) :
    card (Column B T l) % 2 = (l+1) % 2 := by
  rw [column_card, Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp hB, Nat.odd_iff.mp hT]
  omega

/-- Regularity with a uniform gap for either the actual signature
or its opposite. -/
theorem InitialList.hasGap (h : InitialList u L o H M) (hB : Odd (card B)) (hT : Odd (card T))
    {i l g : ℕ} (hl : i+l ≤ M) (hg : g + card T < H)
    {s : Column B T l → ℤˣ}
    (hs : ∀ x y, s x ≠ s y → rowSign T u i l x ≠ rowSign T u i l y) :
    (toHCParam s (listAt L o H i l)).HasGap g := by
  constructor
  · intro x y hxy
    apply coord_injective i l
    apply h.raw_inj (by omega) hl (coord_bound i l x) (coord_bound i l y)
    change listAt L o H i l x = listAt L o H i l y at hxy
    unfold listAt at hxy
    omega
  · intro x
    have he (a : Coord B T) : Even (raw L o H a) := by
      rcases a with a | ⟨j, a⟩
      · exact h.even a
      · rw [raw, offset, center, Int.even_iff]
        have := Nat.odd_iff.mp hT
        omega
    change Even (listAt L o H i l x + card (Column B T l) - 1)
    rw [listAt, Int.even_iff]
    have := Int.even_iff.mp (he (coord i l x))
    have := column_parity hB hT l
    omega
  · intro x y hxy
    have hsign := hs x y hxy
    rw [row_coord, row_coord] at hsign
    have := h.raw_gap hl (coord_bound i l x) (coord_bound i l y) hsign
    change 2 * (g : ℤ) ≤ |listAt L o H i l x - listAt L o H i l y|
    rw [listAt, listAt, sub_sub_sub_cancel_right]
    omega

end Colmez.RankChain
