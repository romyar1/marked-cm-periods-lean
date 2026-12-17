import ColmezArithmetic.RankLists

/-!
# The two ends of the interval of centers

An insertion extends the interval on the right in a forward edge, or
on the left after temporarily negating the smaller signature in a
reverse edge. We check the shifted-entry and sign requirements of
the block rule for the two cases together.
-/

noncomputable section

open New Fintype

namespace Colmez.RankChain

variable {B T : Type} {o H M i q j l : ℕ} {u : B → ℕ} {L : B → ℤ}
    {s : Column B T l → ℤˣ}

/-- The source offset, inserted index and temporary signature in terms
of the target offset and the source length. -/
def Insertion (u : B → ℕ) (q i l j : ℕ) (s : Column B T l → ℤˣ) : Prop :=
  (q = i ∧ j = i+l+1 ∧ s = rowSign T u i l) ∨
  (q = i+1 ∧ j = i+1 ∧ s = -rowSign T u (i+1) l)

theorem Insertion.union (hi : Insertion u q i l j s) (a : Coord B T) :
    occurs i (l+1) a ↔ occurs q l a ∨ ∃ t, a = .inr (j, t) := by
  rcases a with b | ⟨k, t⟩
  · simp [occurs]
  · simp [occurs]
    rcases hi with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega

theorem Insertion.smaller (hi : Insertion u q i l j s) (hl : i+l < M) : q+l ≤ M := by
  rcases hi with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega

theorem Insertion.sign_ne (hi : Insertion u q i l j s) (x y : Column B T l) (hne : s x ≠ s y) :
    rowSign T u q l x ≠ rowSign T u q l y := by
  rcases hi with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · exact hne
  · simpa using hne

theorem forward_sign (i l v : ℕ) :
    (v < i+l+1 → entrySign i l v = entrySign i (l+1) v) ∧
    (i+l+1 ≤ v → entrySign i l v = -entrySign i (l+1) v) := by
  unfold entrySign
  constructor
  · intro h
    congr 1
    omega
  · intro h
    rw [show i+v+min (l+1) (v-i) = i+v+min l (v-i)+1 by omega, pow_succ]
    simp

theorem reverse_sign (i l v : ℕ) :
    (v < i+1 → -entrySign (i+1) l v = entrySign i (l+1) v) ∧
    (i+1 ≤ v → -entrySign (i+1) l v = -entrySign i (l+1) v) := by
  unfold entrySign
  constructor
  · intro h
    rw [show i+1+v+min l (v-(i+1)) = i+v+min (l+1) (v-i)+1 by omega, pow_succ]
    simp
  · intro h
    rw [show i+1+v+min l (v-(i+1)) = i+v+min (l+1) (v-i) by omega]

variable [Fintype T]

theorem InitialList.side (h : InitialList u L o H M) (b : B) (hj : 0 < j) (hj' : j ≤ M) :
    (0 < L b - center o H j → u b < j) ∧ (L b - center o H j < 0 → j ≤ u b) := by
  constructor
  · intro hpos
    by_contra! hle
    have := h.below b j hj hle
    omega
  · intro hneg
    by_contra! hlt
    have := h.above b j hj' hlt
    omega

/-- A common shifted entry keeps its signature if positive and
changes its signature if negative. -/
theorem Insertion.sign (hi : Insertion u q i l j s) (h : InitialList u L o H M)
    (ht : card T < H) (hl : i+l < M) (x : Column B T l) :
    (0 < raw L o H (coord q l x) - center o H j →
      s x = coordSign u i (l+1) (coord q l x)) ∧
    (raw L o H (coord q l x) - center o H j < 0 →
      s x = -coordSign u i (l+1) (coord q l x)) := by
  have hx := coord_bound q l x
  rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [row_coord]
    cases he : coord q l x with
    | inl b =>
      have hh := h.side b (j := q+l+1) (by omega) (by omega)
      exact ⟨fun hp ↦ (forward_sign q l _).1 (hh.1 hp),
        fun hn ↦ (forward_sign q l _).2 (hh.2 hn)⟩
    | inr p =>
      obtain ⟨k, a⟩ := p
      rw [he, occurs] at hx
      have := center_sep o H (show k < q+l+1 by omega)
      have := abs_lt.mp (offset_bound a)
      simp only [raw, coordSign, Sum.elim_inr]
      exact ⟨fun _ ↦ trivial, fun hn ↦ by omega⟩
  · rw [Pi.neg_apply, row_coord]
    cases he : coord (i+1) l x with
    | inl b =>
      have hh := h.side b (j := i+1) (by omega) (by omega)
      exact ⟨fun hp ↦ (reverse_sign i l _).1 (hh.1 hp),
        fun hn ↦ (reverse_sign i l _).2 (hh.2 hn)⟩
    | inr p =>
      obtain ⟨k, a⟩ := p
      rw [he, occurs] at hx
      have := center_sep o H (show i+1 < k by omega)
      have := abs_lt.mp (offset_bound a)
      simp only [raw, coordSign, Sum.elim_inr]
      exact ⟨fun hp ↦ by omega, fun _ ↦ trivial⟩

variable [Fintype B]

/-- Either shift cancels the half-integral correction, leaving the
difference of the raw entry and the doubled center. -/
def weight (o H j d : ℕ) : ℤ := (↑(d / 2) : ℤ) - ↑(o + (2*j+1)*H)

theorem shifted_list (hB : Odd (card B)) (hT : Odd (card T)) (o H j i l r : ℕ)
    (hr : r = l+1 ∨ l = r+1) (x : Column B T l) :
    shiftedEntry (weight o H j (card (Column B T r))) (card (Column B T r))
      (listAt L o H i l) x = raw L o H (coord i l x) - center o H j := by
  have := column_parity hB hT r
  unfold shiftedEntry weight listAt center
  omega

end Colmez.RankChain
