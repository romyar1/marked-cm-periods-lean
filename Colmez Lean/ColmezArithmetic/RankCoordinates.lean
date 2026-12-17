import ColmezArithmetic.RankSigns

/-!
# Common labels for the two insertions

Retain the original index or the absolute block number and position
within the block. The same coordinate labels work for shifts of the
starting point and for extensions of a row.
-/

open New Fintype Matrix

namespace Colmez.RankChain

variable {B T : Type}

/-- Absolute coordinates, shared between rows. -/
abbrev Coord (B T : Type) := B ⊕ ℕ × T

def coord (i : ℕ) : (l : ℕ) → Column B T l → Coord B T
  | 0 => Sum.inl
  | l+1 => Sum.elim (coord i l) (fun a ↦ .inr (i+l+1, a))

def occurs (i l : ℕ) : Coord B T → Prop
  | .inl _ => True
  | .inr (j, _) => i < j ∧ j ≤ i+l

theorem coord_bound (i l : ℕ) (x : Column B T l) : occurs i l (coord i l x) := by
  induction l with
  | zero => trivial
  | succ l ih =>
    change Column B T l ⊕ T at x
    cases x with
    | inl x =>
      change occurs i (l+1) (coord i l x)
      specialize ih x
      cases he : coord i l x with
      | inl b => trivial
      | inr p =>
        rw [he] at ih
        cases p
        simp only [occurs] at ih ⊢
        omega
    | inr a =>
      change i < i+l+1 ∧ i+l+1 ≤ i+(l+1)
      omega

theorem coord_exists (i l : ℕ) (a : Coord B T) (ha : occurs i l a) :
    ∃ x : Column B T l, coord i l x = a := by
  induction l with
  | zero =>
    rcases a with b | ⟨j, t⟩
    · exact ⟨b, rfl⟩
    · simp only [occurs] at ha
      omega
  | succ l ih =>
    by_cases h : occurs i l a
    · obtain ⟨x, hx⟩ := ih h
      exact ⟨Sum.inl x, hx⟩
    · rcases a with b | ⟨j, t⟩
      · exact (h trivial).elim
      · simp only [occurs] at h ha
        have hj : j = i+l+1 := by omega
        subst j
        exact ⟨Sum.inr t, rfl⟩

theorem coord_injective (i l : ℕ) : Function.Injective (coord (B := B) (T := T) i l) := by
  induction l with
  | zero => exact Sum.inl_injective
  | succ l ih =>
    have sep (x : Column B T l) (a : T) : coord i l x ≠ .inr (i+l+1, a) := by
      intro he
      have hx := coord_bound i l x
      rw [he, occurs] at hx
      omega
    intro x y he
    change Column B T l ⊕ T at x y
    cases x <;> cases y
    · exact congrArg Sum.inl (ih he)
    · exact (sep _ _ he).elim
    · exact (sep _ _ he.symm).elim
    · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj he))


def coordSign (u : B → ℕ) (i l : ℕ) : Coord B T → ℤˣ :=
  Sum.elim (fun b ↦ entrySign i l (u b)) (fun _ ↦ 1)

theorem pad_coord (s : B → ℤˣ) (i l : ℕ) (x : Column B T l) :
    padSign T s l x = Sum.elim s (fun _ ↦ 1) (coord i l x) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change Column B T l ⊕ T at x
    cases x with
    | inl x => exact ih x
    | inr a => rfl

theorem row_coord (u : B → ℕ) (i l : ℕ) (x : Column B T l) :
    rowSign T u i l x = coordSign u i l (coord i l x) := by
  cases l with
  | zero => exact congrFun (origin_eq u i) x
  | succ l => exact pad_coord (fun b ↦ entrySign i (l+1) (u b)) i (l+1) x

end Colmez.RankChain
