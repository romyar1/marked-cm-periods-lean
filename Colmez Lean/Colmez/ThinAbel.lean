import Colmez.ThinPartial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The constant term in the weighted prime sum

Section 11.2. For real nonnegative coefficients with the remainder bound in
the paper, the weighted and pole-subtracted sums are related by an exact
constant of one. We first identify both limits with integrals. This leaves
the Artin formalism and the prime ideal theorem as independent inputs.
-/

noncomputable section

namespace Colmez

open Finset Filter MeasureTheory Asymptotics Topology

variable {c : ℕ → ℝ}

private theorem weighted_density_norm {s t : ℝ} (hs : 1 < s) (ht : 1 < t) :
    ‖countingDensity c t * t ^ (1 - s)‖ ≤ ‖countingDensity c t‖ := by
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.le) _)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos ht.le (sub_nonpos.mpr hs.le))

private theorem integrable_weighted_density
    (h : IntegrableOn (countingDensity c) (Set.Ioi 1)) {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t : ℝ => countingDensity c t * t ^ (1 - s)) (Set.Ioi 1) := by
  unfold IntegrableOn at h ⊢
  apply h.norm.mono' (h.aestronglyMeasurable.mul
    (measurable_id.pow_const (1 - s)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using weighted_density_norm hs ht

/-- Dominated convergence at `s = 1`, from within the half-line of
absolute convergence of the Dirichlet series. -/
theorem tendsto_density_integral
    (h : IntegrableOn (countingDensity c) (Set.Ioi 1)) :
    Tendsto (fun s : ℝ => ∫ t in Set.Ioi 1, countingDensity c t * t ^ (1 - s))
      (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Set.Ioi 1, countingDensity c t)) := by
  unfold IntegrableOn at h
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖countingDensity c t‖)
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact (integrable_weighted_density h hs).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using weighted_density_norm hs ht
  · exact h.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 := (zero_lt_one.trans (show (1 : ℝ) < t from ht)).ne'
    have htend : Tendsto (fun s : ℝ => t ^ (1 - s)) (𝓝[>] (1 : ℝ)) (𝓝 (t ^ (1 - (1 : ℝ)))) :=
      (Real.continuousAt_const_rpow ht0).tendsto.comp
        (tendsto_const_nhds.sub nhdsWithin_le_nhds)
    simpa using htend.const_mul (countingDensity c t)

/-- Integral representation after subtracting the simple pole. -/
theorem LSeries_sub_pole_eq (hc : ∀ n, 0 ≤ c n)
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2) {s : ℝ} (hs : 1 < s) :
    LSeries (fun n => (c n : ℂ)) s - 1 / ((s : ℂ) - 1) =
      ((1 + s * ∫ t in Set.Ioi 1, countingDensity c t * t ^ (1 - s) : ℝ) : ℂ) := by
  have hrepr : LSeries (fun n => (c n : ℂ)) s =
      ((s * ∫ t in Set.Ioi (1 : ℝ), (∑ n ∈ Icc 1 ⌊t⌋₊, c n) * t ^ (-(s + 1)) : ℝ) : ℂ) := by
    rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one (by simpa using hs)
      (counting_sum_isBigO hO) hc, Complex.ofReal_mul, ← integral_complex_ofReal]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht.le
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_cpow ht0,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
  have hs' : -s < -1 := neg_lt_neg hs
  have he :
      (∫ t in Set.Ioi (1 : ℝ), (∑ n ∈ Icc 1 ⌊t⌋₊, c n) * t ^ (-(s + 1))) =
        (∫ t in Set.Ioi (1 : ℝ), t ^ (-s)) +
        (∫ t in Set.Ioi 1, countingDensity c t * t ^ (1 - s)) := by
    rw [← integral_add (integrableOn_Ioi_rpow_of_lt hs' zero_lt_one)
      (integrable_weighted_density (integrableOn_countingDensity hO) hs)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 := zero_lt_one.trans (show (1 : ℝ) < t from ht)
    dsimp only [countingDensity]
    rw [show -(s + 1) = -s - 1 by ring, show 1 - s = -s + 1 by ring,
      Real.rpow_sub ht0, Real.rpow_add ht0, Real.rpow_one]
    field_simp
    ring
  rw [hrepr, he, integral_Ioi_rpow_of_lt hs' zero_lt_one, Real.one_rpow]
  have hne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hs.ne')
  push_cast
  rw [show -(s : ℂ) + 1 = -((s : ℂ) - 1) by ring, neg_div_neg_eq]
  field_simp
  ring

/-- The regular part of this L-series at `1` is real, and equals one
plus the integral obtained by truncated summation. -/
theorem tendsto_LSeries_sub_pole (hc : ∀ n, 0 ≤ c n)
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2) :
    Tendsto (fun s : ℝ => LSeries (fun n => (c n : ℂ)) s - 1 / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 ((1 + ∫ t in Set.Ioi 1, countingDensity c t : ℝ) : ℂ)) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have hlim := (hs.mul (tendsto_density_integral (integrableOn_countingDensity hO))).const_add 1
  rw [one_mul] at hlim
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s h using (LSeries_sub_pole_eq hc hO h).symm

/-- Section 11.2, the passage from the prime ideal theorem and the regular
part to the weighted prime-sum constant. -/
theorem tendsto_weighted_sum_of_regular_part {R : ℝ} (hc0 : c 0 = 0) (hc : ∀ n, 0 ≤ c n)
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2)
    (hreg : Tendsto (fun s : ℝ => LSeries (fun n => (c n : ℂ)) s - 1 / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (R : ℂ))) :
    Tendsto (fun Y : ℕ => (∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) -
      Real.log Y) atTop (𝓝 (R - 1)) := by
  have h := Complex.ofReal_injective (tendsto_nhds_unique hreg (tendsto_LSeries_sub_pole hc hO))
  rw [h, add_sub_cancel_left]
  exact tendsto_weighted_sum_integral hc0 hO

end Colmez
