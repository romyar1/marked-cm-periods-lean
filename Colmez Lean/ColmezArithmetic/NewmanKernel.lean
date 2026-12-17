import Colmez.ThinEuler
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.Floor

/-!
# A bounded Laplace kernel for the prime sum

The subtraction at the cutoff in §11.2 makes the weighted prime sum
an integral of a bounded function in logarithmic coordinates. This gives
a second proof by Newman's theorem in which the prime-ideal-theorem error
estimate is unnecessary. We use the Chebyshev bound for boundedness.
-/

noncomputable section

namespace Colmez

open Finset Filter Topology Asymptotics ArithmeticFunction MeasureTheory

variable {c : ℕ → ℝ}

/-- The normalized counting function on the logarithmic scale. -/
def newmanCount (c : ℕ → ℝ) (u : ℝ) : ℂ :=
  ((∑ n ∈ Icc 1 ⌊Real.exp u⌋₊, c n) / Real.exp u : ℝ)

/-- The kernel whose integral up to `log Y` is the centered weighted sum. -/
def newmanKernel (c : ℕ → ℝ) (u : ℝ) : ℂ := newmanCount c u - 1

theorem newmanCount_measurable (c : ℕ → ℝ) : Measurable (newmanCount c) := by
  exact Complex.continuous_ofReal.measurable.comp
    (((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, c n)).comp
      Real.continuous_exp.measurable.nat_floor).div Real.continuous_exp.measurable)

theorem newmanKernel_measurable (c : ℕ → ℝ) : Measurable (newmanKernel c) :=
  (newmanCount_measurable c).sub measurable_const

/-- Uniform bound, with the same constant for all marked types. -/
theorem counting_linear_bound (hc : ∀ n, 0 ≤ c n) (hupper : ∀ n, c n ≤ 2 * vonMangoldt n)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∑ n ∈ Icc 1 ⌊t⌋₊, c n‖ ≤ 2 * (Real.log 4 + 4) * t := by
  rw [Real.norm_of_nonneg (sum_nonneg fun n _ => hc n)]
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊t⌋₊, 2 * vonMangoldt n := sum_le_sum fun n _ => hupper n
    _ = 2 * Chebyshev.psi t := by
      rw [← mul_sum, Chebyshev.psi, ← Icc_add_one_left_eq_Ioc, zero_add]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self ht) (by norm_num)

theorem newmanCount_norm_le (hc : ∀ n, 0 ≤ c n) (hupper : ∀ n, c n ≤ 2 * vonMangoldt n)
    (u : ℝ) : ‖newmanCount c u‖ ≤ 2 * (Real.log 4 + 4) := by
  rw [newmanCount, Complex.norm_real, norm_div, Real.norm_of_nonneg (Real.exp_pos u).le,
    div_le_iff₀ (Real.exp_pos u)]
  exact counting_linear_bound hc hupper (Real.exp_pos u).le

theorem newmanKernel_norm_le (hc : ∀ n, 0 ≤ c n) (hupper : ∀ n, c n ≤ 2 * vonMangoldt n)
    (u : ℝ) : ‖newmanKernel c u‖ ≤ 2 * (Real.log 4 + 4) + 1 := by
  exact (norm_sub_le _ _).trans (add_le_add (newmanCount_norm_le hc hupper u) norm_one.le)

/-- The exact finite sum after the change of variables `x = exp u`.
Only monotonicity of the substitution is needed, so the jumps in the
counting function pose no continuity issue. -/
theorem newmanKernel_truncation (hc0 : c 0 = 0) {Y : ℕ} (hY : 1 ≤ Y) :
    (∫ u in (0 : ℝ)..Real.log Y, newmanKernel c u) =
      (((∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) - Real.log Y : ℝ) : ℂ) := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := countingDensity c)
    (a := 0) (b := Real.log Y) Real.continuous_exp.continuousOn
    (fun x _ => Real.hasDerivAt_exp x) (fun x _ => (Real.exp_pos x).le)
  rw [Real.exp_zero, Real.exp_log hY'] at hsub
  rw [weighted_sum_eq_integral hc0 hY, ← hsub, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [newmanKernel, newmanCount, Function.comp_apply, countingDensity, ← Complex.ofReal_one,
    ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  have hu := Real.exp_pos u
  field_simp

theorem newman_count_isBigO (hc : ∀ n, 0 ≤ c n)
    (hupper : ∀ n, c n ≤ 2 * vonMangoldt n) :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, c n) =O[atTop] fun N => (N : ℝ) ^ (1 : ℝ) := by
  apply IsBigO.of_bound (2 * (Real.log 4 + 4))
  refine Eventually.of_forall fun n => ?_
  simpa only [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.floor_natCast] using
    counting_linear_bound hc hupper (Nat.cast_nonneg n)

/-- The Laplace transform of the normalized count, before subtracting
the constant function. The complex parameter ranges over the entire
open right half-plane. -/
theorem newmanCount_transform (hc : ∀ n, 0 ≤ c n) (hupper : ∀ n, c n ≤ 2 * vonMangoldt n)
    {z : ℂ} (hz : 0 < z.re) :
    (∫ u in Set.Ioi (0 : ℝ), newmanCount c u * Complex.exp (-z * u)) =
      LSeries (fun n => (c n : ℂ)) (z + 1) / (z + 1) := by
  have hs : 1 < (z + 1).re := by simpa
  have hs0 := Complex.ne_zero_of_one_lt_re hs
  rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one hs (newman_count_isBigO hc hupper) hc,
    mul_div_cancel_left₀ _ hs0]
  have he := integral_comp_exp_Ioi (fun t : ℝ =>
    (∑ n ∈ Icc 1 ⌊t⌋₊, (c n : ℂ)) * (t : ℂ) ^ (-(z + 1 + 1))) 0
  rw [Real.exp_zero] at he
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  have hu := Real.exp_pos u
  simp only [newmanCount, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le,
    Real.log_exp]
  rw [show (u : ℂ) * -(z + 1 + 1) = -z * u + (-u) + (-u) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp]
  have hu' := Complex.ofReal_ne_zero.mpr hu.ne'
  field_simp

end Colmez
