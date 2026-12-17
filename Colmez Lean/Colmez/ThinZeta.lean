import Colmez.ThinAbel
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# The zeta contribution to the prime-sum constant

Section 11.2 uses the sign convention `Z = L'/L`. The real part of
the Artin correction at one is all that appears in the inequality.
Its imaginary part vanishes by uniqueness of the limit.
-/

noncomputable section

namespace Colmez

open Filter Topology Asymptotics Finset

theorem tendsto_negative_zeta_log_deriv :
    Tendsto (fun s : ℝ => -deriv riemannZeta s / riemannZeta s - 1 / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
  have h : Tendsto (fun s : ℂ => deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹)
      (𝓝[≠] (1 : ℂ)) (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    tendsto_sub_nhds_zero_iff.mp
      ((isLittleO_one_iff ℂ).mp log_deriv_riemannZeta_add_inv_sub_sub_isLittleO)
  have hcast : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 1))
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact Complex.ofReal_ne_one.mpr (ne_of_gt hs)
  refine (h.comp hcast).neg.congr ?_
  intro s
  simp only [Function.comp_apply, one_div, neg_div]
  ring

variable {c : ℕ → ℝ} {Z : ℂ → ℂ}

/-- With the Artin logarithmic derivative as the correction to `-ζ'/ζ`,
the prime-sum constant is `Z(1) - γ - 1`. No reality assumption on `Z(1)`
is needed. -/
theorem weighted_sum_of_zeta_correction (hc0 : c 0 = 0) (hc : ∀ n, 0 ≤ c n)
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2)
    (hZ : ContinuousAt Z 1)
    (hseries : ∀ s : ℝ, 1 < s → LSeries (fun n => (c n : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s + Z s) :
    (Z 1).im = 0 ∧ Tendsto (fun Y : ℕ =>
      (∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) - Real.log Y) atTop
      (𝓝 ((Z 1).re - Real.eulerMascheroniConstant - 1)) := by
  have hcast : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hreg : Tendsto (fun s : ℝ => LSeries (fun n => (c n : ℂ)) s - 1 / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (-(Real.eulerMascheroniConstant : ℂ) + Z 1)) := by
    refine (tendsto_negative_zeta_log_deriv.add (hZ.tendsto.comp hcast)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    rw [hseries s hs, Function.comp_apply]
    ring
  have hid := tendsto_nhds_unique hreg (tendsto_LSeries_sub_pole hc hO)
  have hi : (Z 1).im = 0 := by simpa using congrArg Complex.im hid
  refine ⟨hi, tendsto_weighted_sum_of_regular_part hc0 hc hO ?_⟩
  have he : (((Z 1).re - Real.eulerMascheroniConstant : ℝ) : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) + Z 1 := by
    apply Complex.ext <;> simp [hi]
    ring
  rw [he]
  exact hreg

/-- It suffices to identify the Dirichlet series for the difference
between the von Mangoldt coefficients and the exit coefficients. The
ordinary von Mangoldt Dirichlet series is supplied by Mathlib. -/
theorem weighted_sum_of_artin_coefficients (hc0 : c 0 = 0) (hc : ∀ n, 0 ≤ c n)
    (hO : (fun t : ℝ => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) - t) =O[atTop]
      fun t => t / Real.log (2 * t) ^ 2)
    (hZ : ContinuousAt Z 1)
    (hcoeff : ∀ s : ℝ, 1 < s →
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) - c n) s = -Z s) :
    (Z 1).im = 0 ∧ Tendsto (fun Y : ℕ =>
      (∑ n ∈ Icc 1 Y, c n * ((n : ℝ)⁻¹ - (Y : ℝ)⁻¹)) - Real.log Y) atTop
      (𝓝 ((Z 1).re - Real.eulerMascheroniConstant - 1)) := by
  apply weighted_sum_of_zeta_correction hc0 hc hO hZ
  intro s hs
  have hs' : 1 < (s : ℂ).re := hs
  have hsub := LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hs')
    (LSeriesSummable_of_sum_norm_bigO_and_nonneg (counting_sum_isBigO hO) hc zero_le_one hs')
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs'] at hsub
  have he := (hcoeff s hs).symm.trans hsub
  linear_combination he

end Colmez
