import Colmez.ThinZeta
import Mathlib.NumberTheory.Chebyshev

/-!
# Regrouping the exit coefficients into prime powers

Section 11.2. Here `β p h` is the average exit fraction at the power
`p ^ h`. The explicit cutoff in the exponent sum includes equality,
where the summand is zero.
-/

noncomputable section

namespace Colmez

open Finset Filter Topology Asymptotics ArithmeticFunction

/-- The real-valued coefficients `λ(n)` in the paper. The value of `β`
off positive prime powers is immaterial because of the Mangoldt factor. -/
def exitCoeff (β : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * β n.minFac (Nat.log n.minFac n) * vonMangoldt n

/-- The weighted exit fraction, averaged at a prime. -/
def exitWeight (β : ℕ → ℕ → ℝ) (p Y : ℕ) : ℝ :=
  ∑' h : ℕ, if 0 < h then β p h * max ((p : ℝ)⁻¹ ^ h - (Y : ℝ)⁻¹) 0 else 0

theorem exitCoeff_prime_pow (β : ℕ → ℕ → ℝ) {p h : ℕ} (hp : p.Prime) (hh : 0 < h) :
    exitCoeff β (p ^ h) = 2 * β p h * Real.log p := by
  rw [exitCoeff, hp.pow_minFac hh.ne', Nat.log_pow hp.one_lt, vonMangoldt_apply_pow hh.ne',
    vonMangoldt_apply_prime hp]

theorem exitCoeff_of_not_prime_pow (β : ℕ → ℕ → ℝ) {n : ℕ} (hn : ¬IsPrimePow n) :
    exitCoeff β n = 0 := by
  rw [exitCoeff, vonMangoldt_eq_zero_iff.mpr hn, mul_zero]

@[simp] theorem exitCoeff_zero (β : ℕ → ℕ → ℝ) : exitCoeff β 0 = 0 := by
  simp [exitCoeff]

theorem exitCoeff_nonneg {β : ℕ → ℕ → ℝ}
    (hβ : ∀ p h : ℕ, p.Prime → 0 < h → 0 ≤ β p h) (n : ℕ) :
    0 ≤ exitCoeff β n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, h, hp, hh, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [exitCoeff_prime_pow β hp hh]
    exact mul_nonneg (mul_nonneg (by norm_num) (hβ p h hp hh))
      (Real.log_nonneg (by exact_mod_cast hp.one_le))
  rw [exitCoeff_of_not_prime_pow β hn]

/-- Regroup by the uniquely determined prime and positive exponent.
The proof applies to any additive target and coefficients supported
on prime powers. -/
theorem sum_prime_powers_by_base {R : Type*} [AddCommMonoid R] (f : ℕ → R)
    (hf : ∀ n, ¬IsPrimePow n → f n = 0) (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ n ∈ Icc 1 Y, f n =
      ∑ p ∈ Nat.primesLE Y, ∑ h ∈ Icc 1 (Nat.log p Y), f (p ^ h) := by
  classical
  rw [← sum_filter_of_ne (p := IsPrimePow) (fun n _ hn => of_not_not fun h => hn (hf n h))]
  rw [sum_sigma' (σ := fun _ => ℕ)]
  symm
  refine sum_bij (fun a _ => a.1 ^ a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨p, h⟩ ha
    obtain ⟨hp, hh⟩ := mem_sigma.mp ha
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hpos : 0 < h := (mem_Icc.mp hh).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pow_pos hprime.pos _,
      Nat.pow_le_of_le_log (by omega) (mem_Icc.mp hh).2⟩,
      (isPrimePow_nat_iff _).mpr ⟨p, h, hprime, hpos, rfl⟩⟩
  · rintro ⟨p, h⟩ ha ⟨q, k⟩ hb he
    obtain ⟨hp, hh⟩ := mem_sigma.mp ha
    obtain ⟨hq, hk⟩ := mem_sigma.mp hb
    have hpair := (Nat.mem_primesLE.mp hp).2.pow_inj' (Nat.mem_primesLE.mp hq).2
      (show 0 < h from (mem_Icc.mp hh).1).ne' (show 0 < k from (mem_Icc.mp hk).1).ne' he
    obtain ⟨rfl, rfl⟩ := (show p = q ∧ h = k from hpair)
    rfl
  · intro n hn
    obtain ⟨hmem, hpow⟩ := mem_filter.mp hn
    obtain ⟨p, h, hp, hh, rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hb := (mem_Icc.mp hmem).2
    refine ⟨⟨p, h⟩, mem_sigma.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_self_pow hh.ne' p).trans hb, hp⟩, mem_Icc.mpr
      ⟨hh, Nat.le_log_of_pow_le hp.one_lt hb⟩⟩, rfl⟩

/-- The infinite sum at a fixed prime truncates at the integer logarithm. -/
theorem exitWeight_eq_sum (β : ℕ → ℕ → ℝ) {p Y : ℕ} (hp : 1 < p) (hY : 1 ≤ Y) :
    exitWeight β p Y =
      ∑ h ∈ Icc 1 (Nat.log p Y), β p h * ((p : ℝ)⁻¹ ^ h - (Y : ℝ)⁻¹) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  unfold exitWeight
  rw [tsum_eq_sum (s := Icc 1 (Nat.log p Y))]
  · apply sum_congr rfl
    intro h hh
    have hh0 : 0 < h := (mem_Icc.mp hh).1
    have hpow := Nat.pow_le_of_le_log (show Y ≠ 0 by omega) (mem_Icc.mp hh).2
    have hle : (Y : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ ^ h := by
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hpow)
    simp only [hh0, ↓reduceIte, max_eq_left (sub_nonneg.mpr hle)]
  intro h hh
  split
  · rename_i hpos
    have hlt : Nat.log p Y < h := lt_of_not_ge fun hle => hh (mem_Icc.mpr ⟨hpos, hle⟩)
    have hpow := (Nat.log_lt_iff_lt_pow hp (by omega : Y ≠ 0)).mp hlt
    have hle : (p : ℝ)⁻¹ ^ h ≤ (Y : ℝ)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (by exact_mod_cast hY) (by exact_mod_cast hpow.le)
    rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
  · rfl

/-- Regrouping and the factor of two in the last prime sum in the paper. -/
theorem weighted_exit_sum (β : ℕ → ℕ → ℝ) (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ n ∈ Icc 1 Y, exitCoeff β n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹) =
      2 * ∑ p ∈ Nat.primesLE Y, exitWeight β p Y * Real.log p := by
  rw [sum_prime_powers_by_base _ (fun n hn => by
    rw [exitCoeff_of_not_prime_pow β hn, zero_mul]) Y hY, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  rw [exitWeight_eq_sum β hprime.one_lt hY, sum_mul, mul_sum]
  apply sum_congr rfl
  intro h hh
  rw [exitCoeff_prime_pow β hprime (mem_Icc.mp hh).1, Nat.cast_pow, inv_pow]
  ring

/-- Section 11.2 in the prime-indexed form used for the sign estimate. -/
theorem tendsto_exit_weight {β : ℕ → ℕ → ℝ} {Z : ℂ → ℂ}
    (hβ : ∀ p h : ℕ, p.Prime → 0 < h → 0 ≤ β p h)
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, exitCoeff β n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2)
    (hZ : ContinuousAt Z 1)
    (hcoeff : ∀ s : ℝ, 1 < s →
      LSeries (fun n => (vonMangoldt n : ℂ) - exitCoeff β n) s = -Z s) :
    (Z 1).im = 0 ∧ Tendsto (fun Y : ℕ =>
      2 * (∑ p ∈ Nat.primesLE Y, exitWeight β p Y * Real.log p) - Real.log Y) atTop
      (𝓝 ((Z 1).re - Real.eulerMascheroniConstant - 1)) := by
  obtain ⟨hi, h⟩ := weighted_sum_of_artin_coefficients (exitCoeff_zero β)
    (exitCoeff_nonneg hβ) hO hZ hcoeff
  refine ⟨hi, h.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with Y hY
  rw [weighted_exit_sum β Y hY]

end Colmez
