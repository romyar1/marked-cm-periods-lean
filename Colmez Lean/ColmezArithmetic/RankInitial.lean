import ColmezArithmetic.RankLists

/-!
# Initial real list of the lower chain

The consecutive segment has length `k-1`. The entry with tail index
`b` is the double of `-o-(b+1)Δ`, where `Δ = 2H`. This verifies the
interval hypotheses for all the subsequent insertions.
-/

open Fintype

namespace Colmez.RankChain

abbrev Start (k M : ℕ) := Fin (k-1) ⊕ Fin M

variable {k M o H : ℕ}

def label : Start k M → ℕ
  | .inl _ => 0
  | .inr b => b.val

def initial (o H : ℕ) : Start k M → ℤ
  | .inl a => (k : ℤ) - 2 - 2 * a.val
  | .inr b => -2 * (↑(o + (2*b.val+2)*H) : ℤ)

theorem start_card (k M : ℕ) : card (Start k M) = k-1+M := by simp [Start]

theorem start_odd (hk : Even k) (hk' : 2 ≤ k) (hm : Even M) : Odd (card (Start k M)) := by
  rw [start_card, Nat.odd_iff]
  rw [Nat.even_iff] at hk hm
  omega

theorem initial_list (hk : Even k) (ho : k ≤ 2 * o) (hH : 0 < H) :
    InitialList (label (k := k) (M := M)) (initial o H) o H M := by
  constructor
  · intro x y he
    rcases x with a | a <;> rcases y with b | b <;> simp only [initial] at he
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · have hmul : (2*a.val+2)*H = (2*b.val+2)*H := by omega
      have := Nat.eq_of_mul_eq_mul_right hH hmul
      exact congrArg Sum.inr (Fin.ext (by omega))
  · intro b
    rw [Nat.even_iff] at hk
    cases b <;> rw [initial, Int.even_iff] <;> omega
  · intro b
    cases b <;> rw [label] <;> omega
  · intro b j _ hj
    rcases b with a | a <;> rw [label] at hj <;> rw [center, initial]
    · rw [Nat.add_mul, one_mul]
      omega
    · have := Nat.mul_le_mul_right H (show 2*a.val+2+1 ≤ 2*j+1 by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
  · intro b j hj hj'
    rcases b with a | a <;> rw [label] at hj'
    · omega
    · have := Nat.mul_le_mul_right H (show 2*j+1+1 ≤ 2*a.val+2 by omega)
      rw [Nat.add_mul, one_mul] at this
      rw [center, initial]
      omega

end Colmez.RankChain
