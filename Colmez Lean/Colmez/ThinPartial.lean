import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Partial summation for the truncated prime sum

Section 11.2. Write `A(t)` for the counting function of the coefficients.
Abel summation shows that the subtraction of `1/Y` cancels the endpoint
term exactly. The remaining integral has density `(A(t) - t) / t^2`.
-/

noncomputable section

namespace Colmez

open Finset Filter MeasureTheory Asymptotics Topology

/-- Error density at the pole, before the Mellin weight is applied. -/
def countingDensity (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ((∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) * (t ^ 2)⁻¹

variable {c : ℕ → ℝ}

/-- The error bound in Section 11 implies linear growth of the coefficients'
partial sums, as required by the integral representation of an L-series. -/
theorem counting_sum_isBigO
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2) :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, c n) =O[atTop] fun N => (N : ℝ) ^ (1 : ℝ) := by
  have hmajor : (fun t : ℝ => t / Real.log (2 * t) ^ 2) =O[atTop] fun t => t := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)] with t ht hlog
    have hl : 1 ≤ Real.log (2 * t) := hlog.trans (Real.log_le_log ht (by linarith))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht.le]
    exact div_le_self ht.le (one_le_pow₀ hl)
  have hlin := ((hO.trans hmajor).add (isBigO_refl (fun t : ℝ => t) atTop)).natCast_atTop
  simpa only [Nat.floor_natCast, sub_add_cancel, Real.rpow_one] using hlin

private theorem local_count (c : ℕ → ℝ) :
    LocallyIntegrableOn (fun t : ℝ => ∑ n ∈ Icc 1 ⌊t⌋₊, c n) (Set.Ici 1) := by
  simpa only [one_mul] using
    locallyIntegrableOn_mul_sum_Icc (m := 1) c zero_le_one (locallyIntegrableOn_const 1)

private theorem continuous_inv_sq :
    ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici 1) := by
  exact (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (zero_lt_one.trans_le ht).ne'

/-- Integrability at infinity uses only the square of the logarithm
in the error term. The change of variable is `u = log t`. -/
theorem integrableOn_countingDensity
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2) :
    IntegrableOn (countingDensity c) (Set.Ioi 1) := by
  have hloc : LocallyIntegrableOn (countingDensity c) (Set.Ici 1) :=
    ((local_count c).sub (continuousOn_id.locallyIntegrableOn measurableSet_Ici)).mul_continuousOn
      continuous_inv_sq isLocallyClosed_Ici
  have htail : IntegrableAtFilter (fun t : ℝ => t⁻¹ * (Real.log t ^ 2)⁻¹) atTop := by
    refine ⟨Set.Ioi 2, Ioi_mem_atTop _, ?_⟩
    have h := (integrableOn_comp_log_Ioi (fun u => u ^ (-2 : ℝ))
      (by norm_num : (0 : ℝ) < 2)).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (Real.log_pos (by norm_num)))
    apply h.congr_fun _ measurableSet_Ioi
    intro t ht
    have hl := Real.log_pos (show 1 < t from lt_trans (by norm_num : (1 : ℝ) < 2) ht)
    simp only [smul_eq_mul, Real.rpow_neg hl.le, Real.rpow_two]
  refine Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
    (hloc.integrableOn_of_isBigO_atTop ?_ htail)
  refine (hO.mul (isBigO_refl (fun t : ℝ => (t ^ 2)⁻¹) atTop)).trans ?_
  apply IsBigO.of_bound'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hle := Real.log_le_log ht0 (show t ≤ 2 * t by linarith)
  have hl' := hl.trans_le hle
  have he : t / Real.log (2 * t) ^ 2 * (t ^ 2)⁻¹ = t⁻¹ * (Real.log (2 * t) ^ 2)⁻¹ := by
    field_simp
  rw [he, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ hl.le hle 2)) (by positivity)

private theorem sum_zero_eq_sum_one (hc : c 0 = 0) (n : ℕ) :
    ∑ i ∈ Icc 0 n, c i = ∑ i ∈ Icc 1 n, c i := by
  rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp), hc, zero_add, zero_add]

/-- Exact cancellation of the Abel endpoint against the subtraction in the
kernel. This formula requires no bound on the counting function. -/
theorem weighted_sum_eq_integral (hc : c 0 = 0) {Y : ℕ} (hY : 1 ≤ Y) :
    (∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) - Real.log Y =
      ∫ t in (1 : ℝ)..Y, countingDensity c t := by
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have habel := sum_mul_eq_sub_integral_mul₀' (f := fun t : ℝ => t⁻¹) c hc Y
    (fun _ ht => (hasDerivAt_inv (zero_lt_one.trans_le ht.1).ne').differentiableAt)
    (by rw [deriv_inv']
        exact (continuous_inv_sq.neg.mono Set.Icc_subset_Ici_self).integrableOn_Icc)
  simp only [deriv_inv, sum_zero_eq_sum_one hc, neg_mul, integral_neg, sub_neg_eq_add] at habel
  rw [sum_zero_eq_sum_one (c := fun n => (n : ℝ)⁻¹ * c n) (by simp)] at habel
  have hcount := ((local_count c).mul_continuousOn continuous_inv_sq isLocallyClosed_Ici
    |>.integrableOn_compact_subset (show Set.Icc (1 : ℝ) Y ⊆ Set.Ici 1 from Set.Icc_subset_Ici_self) isCompact_Icc
    |>.mono_set Set.Ioc_subset_Icc_self)
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 Y) := by
    have hcon : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 Y) :=
      continuousOn_id.inv₀ fun _ ht => (zero_lt_one.trans_le ht.1).ne'
    exact hcon.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hlog : Real.log Y = ∫ t in Set.Ioc (1 : ℝ) Y, t⁻¹ := by
    rw [← intervalIntegral.integral_of_le hY', integral_inv, div_one]
    simp [Set.uIcc_of_le hY']
  have hs : (∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) =
      (∑ n ∈ Icc 1 Y, (n : ℝ)⁻¹ * c n) - (Y : ℝ)⁻¹ * ∑ n ∈ Icc 1 Y, c n := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs, habel, add_sub_cancel_left, hlog, intervalIntegral.integral_of_le hY']
  have hi : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ * ∑ n ∈ Icc 1 ⌊t⌋₊, c n) (Set.Ioc 1 Y) :=
    hcount.congr_fun (fun _ _ => mul_comm _ _) measurableSet_Ioc
  rw [← integral_sub hi hinv]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht0 := zero_lt_one.trans ht.1
  unfold countingDensity
  field_simp

/-- Convergence of the weighted sum to the integral of the error density. -/
theorem tendsto_weighted_sum_integral (hc0 : c 0 = 0)
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2) :
    Tendsto (fun Y : ℕ =>
      (∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) - Real.log Y) atTop
      (𝓝 (∫ t in Set.Ioi 1, countingDensity c t)) := by
  refine (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_countingDensity hO)
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Y hY using (weighted_sum_eq_integral hc0 hY).symm

end Colmez
