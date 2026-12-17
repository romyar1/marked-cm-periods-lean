import Colmez.ThinPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Reducing the analytic inputs to the Euler coefficients and the prime terms

The exponent-one prime estimate suffices in Section 11.2 because the
contribution of higher powers is bounded by twice the difference of
Chebyshev's two functions. The general Euler coefficient includes the
ramified primes, so no Euler factor is deleted.
-/

noncomputable section

namespace Colmez

open Finset Filter Topology Asymptotics ArithmeticFunction

/-- Coefficients of `-Z(ψ,s)`. The values `ψ p h` are the traces of the
`h`th power of Frobenius on the inertia invariants, extended linearly. -/
def eulerCoeff (ψ : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ψ n.minFac (Nat.log n.minFac n) * vonMangoldt n

theorem eulerCoeff_prime_pow (ψ : ℕ → ℕ → ℂ) {p h : ℕ} (hp : p.Prime) (hh : 0 < h) :
    eulerCoeff ψ (p ^ h) = ψ p h * Real.log p := by
  rw [eulerCoeff, hp.pow_minFac hh.ne', Nat.log_pow hp.one_lt, vonMangoldt_apply_pow hh.ne',
    vonMangoldt_apply_prime hp]

variable {β : ℕ → ℕ → ℝ} {ψ : ℕ → ℕ → ℂ}

theorem vonMangoldt_sub_exitCoeff
    (hψ : ∀ p h : ℕ, p.Prime → 0 < h → 2 * (β p h : ℂ) = 1 - ψ p h) :
    (fun n => (vonMangoldt n : ℂ) - exitCoeff β n) = eulerCoeff ψ := by
  funext n
  by_cases hn : IsPrimePow n
  · obtain ⟨p, h, hp, hh, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [exitCoeff_prime_pow β hp hh, eulerCoeff_prime_pow ψ hp hh,
      vonMangoldt_apply_pow hh.ne', vonMangoldt_apply_prime hp]
    push_cast
    rw [hψ p h hp hh]
    ring
  rw [exitCoeff_of_not_prime_pow β hn, eulerCoeff, vonMangoldt_eq_zero_iff.mpr hn]
  simp

private theorem sqrt_isBigO_log_error :
    Real.sqrt =O[atTop] (fun t : ℝ => t / Real.log (2 * t) ^ 2) := by
  apply IsBigO.of_bound 4
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).eventuallyLE]
    with t ht hlog
  have ht0 : 0 < t := by linarith
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hlogpos : 0 < Real.log (2 * t) := Real.log_pos (by linarith)
  have hle : Real.log (2 * t) ≤ 2 * Real.log t := by
    rw [Real.log_mul (by norm_num) ht0.ne']
    linarith [Real.log_le_log (by norm_num) ht]
  have hbound : Real.log (2 * t) ^ 2 ≤ 4 * Real.sqrt t := by
    nlinarith [pow_le_pow_left₀ hlogpos.le hle 2]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm, Real.mul_self_sqrt ht0.le]

/-- Domination of the higher prime powers for arbitrary exit fractions. -/
theorem higher_exit_sum_le
    (hβ : ∀ p h : ℕ, p.Prime → 0 < h → β p h ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ‖(∑ n ∈ Icc 1 ⌊t⌋₊, exitCoeff β n) -
      (∑ p ∈ Nat.primesLE ⌊t⌋₊, 2 * β p 1 * Real.log p)‖ ≤
        2 * ‖Chebyshev.psi t - Chebyshev.theta t‖ := by
  have hp : ∑ p ∈ Nat.primesLE ⌊t⌋₊, 2 * β p 1 * Real.log p =
      ∑ p ∈ Ioc 0 ⌊t⌋₊ with p.Prime, exitCoeff β p := by
    rw [← Nat.primesLE_eq_filter_Ioc_zero]
    refine sum_congr rfl fun p hp => ?_
    simpa using (exitCoeff_prime_pow β (Nat.mem_primesLE.mp hp).2
      (show 0 < (1 : ℕ) from Nat.zero_lt_one)).symm
  have hnonneg (n : ℕ) : 0 ≤ exitCoeff β n :=
    exitCoeff_nonneg (fun p h hp hh => (hβ p h hp hh).1) n
  have hupper (n : ℕ) : exitCoeff β n ≤ 2 * vonMangoldt n := by
    by_cases hn : IsPrimePow n
    · obtain ⟨p, h, hp', hh, rfl⟩ := (isPrimePow_nat_iff _).mp hn
      rw [exitCoeff_prime_pow β hp' hh, vonMangoldt_apply_pow hh.ne', vonMangoldt_apply_prime hp']
      have hl := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp'.one_le)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (hβ p h hp' hh).2) hl
    rw [exitCoeff_of_not_prime_pow β hn, vonMangoldt_eq_zero_iff.mpr hn, mul_zero]
  have hsplit := sum_filter_add_sum_filter_not (Ioc 0 ⌊t⌋₊) Nat.Prime (exitCoeff β)
  rw [hp, show Icc 1 ⌊t⌋₊ = Ioc 0 ⌊t⌋₊ from Icc_add_one_left_eq_Ioc 0 _,
    ← hsplit, add_sub_cancel_left, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Real.norm_of_nonneg (sum_nonneg fun n _ => hnonneg n),
    Real.norm_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg), mul_sum]
  exact sum_le_sum (fun n _ => hupper n)

/-- Transfer the prime-ideal-theorem error term from primes to all
coefficients. Only the range `0 ≤ β ≤ 1` is used at higher powers. -/
theorem exit_count_of_prime_estimate
    (hβ : ∀ p h : ℕ, p.Prime → 0 < h → β p h ∈ Set.Icc (0 : ℝ) 1)
    (hO : (fun t : ℝ => (∑ p ∈ Nat.primesLE ⌊t⌋₊, 2 * β p 1 * Real.log p) - t)
      =O[atTop] fun t => t / Real.log (2 * t) ^ 2) :
    (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, exitCoeff β n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2 := by
  have hhigh : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, exitCoeff β n) -
      (∑ p ∈ Nat.primesLE ⌊t⌋₊, 2 * β p 1 * Real.log p)) =O[atTop]
      (Chebyshev.psi - Chebyshev.theta) :=
    IsBigO.of_bound 2 (Eventually.of_forall (higher_exit_sum_le hβ))
  have h := (hhigh.trans (Chebyshev.isBigO_psi_sub_theta_sqrt.trans sqrt_isBigO_log_error)).add hO
  simpa only [sub_add_sub_cancel] using h

/-- The complete analytic reduction for the weighted prime sum in the
paper. The two arithmetic inputs are a prime estimate and the Euler
expansion of the Artin term, assumed continuous at one. -/
theorem tendsto_exit_weight_of_prime_estimate {Z : ℂ → ℂ}
    (hβ : ∀ p h : ℕ, p.Prime → 0 < h → β p h ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ p h : ℕ, p.Prime → 0 < h → 2 * (β p h : ℂ) = 1 - ψ p h)
    (hO : (fun t : ℝ => (∑ p ∈ Nat.primesLE ⌊t⌋₊, 2 * β p 1 * Real.log p) - t)
      =O[atTop] fun t => t / Real.log (2 * t) ^ 2)
    (hZ : ContinuousAt Z 1) (hcoeff : ∀ s : ℝ, 1 < s → LSeries (eulerCoeff ψ) s = -Z s) :
    (Z 1).im = 0 ∧ Tendsto (fun Y : ℕ =>
      2 * (∑ p ∈ Nat.primesLE Y, exitWeight β p Y * Real.log p) - Real.log Y) atTop
      (𝓝 ((Z 1).re - Real.eulerMascheroniConstant - 1)) := by
  refine tendsto_exit_weight (fun p h hp hh => (hβ p h hp hh).1)
    (exit_count_of_prime_estimate hβ hO) hZ ?_
  rw [vonMangoldt_sub_exitCoeff hψ]
  exact hcoeff

end Colmez
