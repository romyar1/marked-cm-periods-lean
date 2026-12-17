import Lib.DiscreteSeries.FlenstedJensen.Defs

/-!
# The index sets and signatures of the triangle

Every step adjoins the same positive block. The signs of the initial
entries depend on their labels and the interval of inserted centers.
We check the balance of negative indices on each square entry by entry.
-/

open New New.Exchange Fintype Matrix

namespace Colmez.RankChain

/-- The initial coordinates followed by `l` copies of the new block. -/
def Column (B T : Type) : ℕ → Type
  | 0 => B
  | l + 1 => Column B T l ⊕ T

variable {B T : Type}

instance columnFintype [Fintype B] [Fintype T] : ∀ l, Fintype (Column B T l)
  | 0 => inferInstanceAs (Fintype B)
  | l + 1 =>
    letI : Fintype (Column B T l) := columnFintype l
    inferInstanceAs (Fintype (Column B T l ⊕ T))

instance columnDecidableEq [DecidableEq B] [DecidableEq T] : ∀ l, DecidableEq (Column B T l)
  | 0 => inferInstanceAs (DecidableEq B)
  | l + 1 =>
    letI : DecidableEq (Column B T l) := columnDecidableEq l
    inferInstanceAs (DecidableEq (Column B T l ⊕ T))

instance columnNonempty [Nonempty B] : ∀ l, Nonempty (Column B T l)
  | 0 => inferInstanceAs (Nonempty B)
  | l + 1 => ⟨Sum.inl (Classical.choice (columnNonempty l))⟩

variable (T) (u : B → ℕ)

/-- One sign from the original block, after insertion of the centers
numbered from `i+1` through `i+l`. -/
def entrySign (i l j : ℕ) : ℤˣ := (-1)^(i + j + min l (j-i))

/-- At length zero the spaces are successive opposites. -/
def originSign : ℕ → B → ℤˣ
  | 0 => fun x ↦ (-1)^(u x)
  | i + 1 => -originSign i

theorem origin_eq (i : ℕ) : originSign u i = fun x ↦ entrySign i 0 (u x) := by
  induction i with
  | zero => funext x; simp [entrySign, originSign]
  | succ i ih =>
    funext x
    rw [originSign, ih, Pi.neg_apply]
    simp [entrySign, show i + 1 + u x = i + u x + 1 by omega, pow_succ]

/-- Extend the initial signs by positive blocks. -/
def padSign (s : B → ℤˣ) : (l : ℕ) → Column B T l → ℤˣ
  | 0 => s
  | l + 1 => padSign s l ⊕ᵥ 1

/-- The signature in row `i`, column `l`. -/
def rowSign (i : ℕ) : (l : ℕ) → Column B T l → ℤˣ
  | 0 => originSign u i
  | l + 1 => padSign T (fun x ↦ entrySign i (l+1) (u x)) (l+1)

variable [Fintype B] [Fintype T]

theorem column_card (l : ℕ) : card (Column B T l) = card B + l * card T := by
  induction l with
  | zero => change card B = _; simp
  | succ l ih =>
    change card (Column B T l ⊕ T) = _
    rw [card_sum, ih, Nat.succ_mul, add_assoc]

theorem pad_count (s : B → ℤˣ) (l : ℕ) :
    negCount (padSign T s l) = negCount s := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change negCount (padSign T s l ⊕ᵥ (1 : T → ℤˣ)) = _
    rw [negCount_sumElim, negCount_one, add_zero, ih]

theorem row_count (i l : ℕ) :
    negCount (rowSign T u i l) = negCount (fun x ↦ entrySign i l (u x)) := by
  cases l with
  | zero => exact congrArg negCount (origin_eq u i)
  | succ l => exact pad_count T _ _

theorem row_count_le (i l : ℕ) : negCount (rowSign T u i l) ≤ card B := by
  rw [row_count, negCount]
  exact card_subtype_le _

/-- At each original entry the signs on the two sides agree either
in order or in the reverse order, according to the new center. -/
theorem sign_balance (i l j : ℕ) :
    (entrySign i (l+1) j = entrySign i (l+2) j ∧
      entrySign (i+1) (l+1) j = entrySign (i+1) l j) ∨
    (entrySign i (l+1) j = entrySign (i+1) l j ∧
      entrySign (i+1) (l+1) j = entrySign i (l+2) j) := by
  unfold entrySign
  by_cases h : j < i+l+2
  · left
    constructor <;> congr 1 <;> omega
  · right
    constructor <;> congr 1 <;> omega

/-- The exact equality of signatures in the four-space exchange. -/
theorem square_signs (i l : ℕ) :
    negCount (rowSign T u i (l+1) ⊕ᵥ rowSign T u (i+1) (l+1)) =
      negCount (rowSign T u i (l+2)) + negCount (rowSign T u (i+1) l) := by
  have hsum (s : B → ℤˣ) : negCount s = ∑ x, if s x = -1 then 1 else 0 := by
    simp [negCount, card_subtype]
  simp only [negCount_sumElim, row_count, hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases sign_balance i l (u x) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, add_comm]

end Colmez.RankChain
