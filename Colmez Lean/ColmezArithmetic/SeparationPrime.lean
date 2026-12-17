import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares

/-!
# The auxiliary quadratic prime in §3

For the odd primes in the prescribed set, the stronger congruence
d ≡ −1 suffices. If their product is P, the single class 2P − 1 modulo
4P is simultaneously 1 modulo 4 and −1 modulo each of them.
-/

namespace Colmez
open Finset

private theorem odd_product (S : Finset ℕ) (hS : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx]
    exact (hS x (mem_insert_self _ _)).mul (ih fun p hp => hS p (mem_insert_of_mem hp))

/-- Dirichlet's theorem supplies an arbitrarily large auxiliary prime.
The lower bound can in particular exclude every previously used prime. -/
theorem exists_separating_prime (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (B : ℕ) :
    ∃ d : ℕ, B < d ∧ d.Prime ∧ d ≡ 1 [MOD 4] ∧
      ∀ p ∈ S, p ≠ 2 → p ∣ d + 1 := by
  let P := ∏ p ∈ S.erase 2, p
  have hP : Odd P := odd_product _ fun p hp =>
    (hS p (mem_erase.mp hp).2).odd_of_ne_two (mem_erase.mp hp).1
  have hq : 4 * P ≠ 0 := Nat.mul_ne_zero (by decide) hP.pos.ne'
  have hc : IsCoprime (2 * (P : ℤ) - 1) ((4 * P : ℕ) : ℤ) := by
    refine ⟨-2 * P - 1, P, ?_⟩
    push_cast
    ring
  obtain ⟨d, hd, hprime, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq B hq hc
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp he
  push_cast at hk
  refine ⟨d, hd, hprime, ?_, ?_⟩
  · rw [Nat.modEq_iff_dvd]
    obtain ⟨j, hj⟩ := hP
    refine ⟨k * P - j, ?_⟩
    have hj' : (P : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast hj
    push_cast
    linear_combination hk - 2 * hj'
  · intro p hp hp2
    have hdv : p ∣ P := dvd_prod_of_mem (fun n : ℕ => n) (mem_erase.mpr ⟨hp2, hp⟩)
    apply hdv.trans
    rw [← Int.natCast_dvd_natCast]
    refine ⟨2 - 4 * k, ?_⟩
    push_cast
    linear_combination -hk

/-- The new prime itself admits a square root of −1, distinct from its
negative. -/
theorem separating_prime_gaussian {d : ℕ} (hd : d.Prime) (he : d ≡ 1 [MOD 4]) :
    ∃ a : ℕ, d ∣ 1 + a ^ 2 ∧ ¬ d ∣ 2 * a := by
  have : Fact d.Prime := ⟨hd⟩
  have h4 : d % 4 = 1 := he
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := d)).mpr (by omega)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_mul] at hx
    exact neg_ne_zero.mpr one_ne_zero hx
  refine ⟨x.val, ?_, fun h => ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hx, add_neg_cancel]
  · rcases hd.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hd.two_le
      omega
    · exact hx0 ((ZMod.natCast_zmod_val x).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))

end Colmez
