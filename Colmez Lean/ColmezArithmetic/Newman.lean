import ColmezArithmetic.NewmanTransform
import TauCeti.NumberTheory.LSeries.Newman.Tauberian

/-!
# An alternative proof of the prime-sum limit in §11.2

Apply the Tau Ceti formalization of Newman's Tauberian theorem to
the logarithmically rescaled counting function. The transform involves
the logarithmic derivative of the regularized zeta function. The argument
uses no prime number theorem or uniform zero-free region.
-/

noncomputable section

namespace Colmez

open Finset Filter Topology ArithmeticFunction

/-- A prime-sum limit using only a pointwise bound by the Mangoldt function
and continuation of the correction to the line of real part one. -/
theorem weighted_sum_of_newman {c : ℕ → ℝ} {Z : ℂ → ℂ}
    (hc0 : c 0 = 0) (hc : ∀ n, 0 ≤ c n) (hupper : ∀ n, c n ≤ 2 * vonMangoldt n)
    (hZ : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ Z s)
    (hcoeff : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (vonMangoldt n : ℂ) - c n) s = -Z s) :
    (Z 1).im = 0 ∧ Tendsto (fun Y : ℕ =>
      (∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) - Real.log Y) atTop
      (𝓝 ((Z 1).re - Real.eulerMascheroniConstant - 1)) := by
  have hN := TauCeti.LSeries.newmanLaplace_tendsto_integral_of_analyticAt
    (newmanKernel_measurable c).aestronglyMeasurable
    (fun u _ => newmanKernel_norm_le hc hupper u) (newmanRegular_analytic hZ)
    (newmanRegular_transform hc hupper hcoeff)
  rw [newmanRegular_zero] at hN
  have hlim : Tendsto (fun Y : ℕ =>
      (((∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) - Real.log Y : ℝ) : ℂ))
      atTop (𝓝 (Z 1 - Real.eulerMascheroniConstant - 1)) := by
    refine (hN.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with Y hY using newmanKernel_truncation hc0 hY
  constructor
  · have hi := (Complex.continuous_im.tendsto _).comp hlim
    simp only [Function.comp_def, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
      sub_zero] at hi
    exact tendsto_nhds_unique hi tendsto_const_nhds
  · simpa only [Function.comp_def, Complex.ofReal_re, Complex.sub_re, Complex.one_re] using
      (Complex.continuous_re.tendsto _).comp hlim

/-- The alternative endpoint for marked exit fractions. The Euler
expansion is required only on the half-plane of absolute convergence,
and the Artin term must be analytic at each boundary point. -/
theorem tendsto_exit_weight_of_newman {β : ℕ → ℕ → ℝ} {ψ : ℕ → ℕ → ℂ} {Z : ℂ → ℂ}
    (hβ : ∀ p h : ℕ, p.Prime → 0 < h → β p h ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ p h : ℕ, p.Prime → 0 < h → 2 * (β p h : ℂ) = 1 - ψ p h)
    (hZ : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ Z s)
    (hcoeff : ∀ s : ℂ, 1 < s.re → LSeries (eulerCoeff ψ) s = -Z s) :
    (Z 1).im = 0 ∧ Tendsto (fun Y : ℕ =>
      2 * (∑ p ∈ Nat.primesLE Y, exitWeight β p Y * Real.log p) - Real.log Y) atTop
      (𝓝 ((Z 1).re - Real.eulerMascheroniConstant - 1)) := by
  have hupper (n : ℕ) : exitCoeff β n ≤ 2 * vonMangoldt n := by
    by_cases hn : IsPrimePow n
    · obtain ⟨p, h, hp, hh, rfl⟩ := (isPrimePow_nat_iff _).mp hn
      rw [exitCoeff_prime_pow β hp hh, vonMangoldt_apply_pow hh.ne', vonMangoldt_apply_prime hp]
      have hl := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (hβ p h hp hh).2) hl
    rw [exitCoeff_of_not_prime_pow β hn, vonMangoldt_eq_zero_iff.mpr hn, mul_zero]
  have h := weighted_sum_of_newman (exitCoeff_zero β)
    (exitCoeff_nonneg (fun p k hp hk => (hβ p k hp hk).1)) hupper hZ
    (by rw [vonMangoldt_sub_exitCoeff hψ]; exact hcoeff)
  refine ⟨h.1, h.2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with Y hY
  rw [weighted_exit_sum β Y hY]

end Colmez
