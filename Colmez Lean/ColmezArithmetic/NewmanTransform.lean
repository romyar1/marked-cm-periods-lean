import ColmezArithmetic.NewmanKernel

/-!
# Continuation of the Laplace transform to the imaginary axis

For the centered weighted prime sum one needs only analyticity of the
Artin term at each point of the line of real part one. No fixed strip of
analyticity or quantitative bound on the logarithmic derivative is used.
-/

noncomputable section

namespace Colmez

open MeasureTheory ArithmeticFunction

variable {c : ℕ → ℝ} {Z : ℂ → ℂ}

theorem newmanKernel_transform (hc : ∀ n, 0 ≤ c n) (hupper : ∀ n, c n ≤ 2 * vonMangoldt n)
    {z : ℂ} (hz : 0 < z.re) :
    (∫ u in Set.Ici (0 : ℝ), newmanKernel c u * Complex.exp (-z * u)) =
      LSeries (fun n => (c n : ℂ)) (z + 1) / (z + 1) - 1 / z := by
  have hneg : (-z).re < 0 := by simpa
  have he := integrableOn_exp_mul_complex_Ioi hneg 0
  have hi : IntegrableOn (fun u : ℝ => newmanCount c u * Complex.exp (-z * u))
      (Set.Ioi 0) := by
    have hcont : Continuous (fun u : ℝ => Complex.exp (-z * u)) := by fun_prop
    refine (he.norm.const_mul (2 * (Real.log 4 + 4))).mono'
      ((newmanCount_measurable c).aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun u => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (newmanCount_norm_le hc hupper u) (norm_nonneg _)
  simp only [newmanKernel, sub_mul, one_mul]
  rw [integral_Ici_eq_integral_Ioi, integral_sub hi he, newmanCount_transform hc hupper hz,
    integral_exp_mul_complex_Ioi hneg]
  simp

/-- The regularized transform. We use the entire function
`riemannZeta₁ s = (s - 1) ζ(s)` with its analytic value at one. -/
def newmanRegular (Z : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Z (z + 1) - deriv riemannZeta₁ (z + 1) / riemannZeta₁ (z + 1) - 1) / (z + 1)

theorem newmanRegular_zero (Z : ℂ → ℂ) :
    newmanRegular Z 0 = Z 1 - Real.eulerMascheroniConstant - 1 := by
  simp [newmanRegular]

private theorem zeta_regular_nonzero {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h : s = 1
  · simp [h]
  have hne := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_eq_inv_sub_mul h] at hne
  exact right_ne_zero_of_mul hne

theorem newmanRegular_analytic (hZ : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ Z s)
    (z : ℂ) (hz : z.re = 0) : AnalyticAt ℂ (newmanRegular Z) z := by
  have hs : (z + 1).re = 1 := by simp [hz]
  have hs0 : z + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by rw [hs]; norm_num)
  have hζ := differentiable_riemannZeta₁.analyticAt (z + 1)
  have hshift : AnalyticAt ℂ (fun w : ℂ => w + 1) z := by fun_prop
  have hA := ((hZ (z + 1) hs).sub (hζ.deriv.div hζ
    (zeta_regular_nonzero hs.ge))).sub (analyticAt_const (v := (1 : ℂ)))
  exact (hA.comp (f := fun w : ℂ => w + 1) (x := z) hshift).div hshift hs0

private theorem zeta_regular_log_deriv {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      1 / (s - 1) - deriv riemannZeta₁ s / riemannZeta₁ s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hd := sub_ne_zero.mpr hs1
  have hn := zeta_regular_nonzero hs.le
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1]
  field_simp
  ring

/-- Relation with the full complex L-series in the open half-plane.
The displayed expression is regular at the origin. -/
theorem newmanRegular_transform (hc : ∀ n, 0 ≤ c n) (hupper : ∀ n, c n ≤ 2 * vonMangoldt n)
    (hcoeff : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (vonMangoldt n : ℂ) - c n) s = -Z s)
    (z : ℂ) (hz : 0 < z.re) :
    newmanRegular Z z = ∫ u in Set.Ici (0 : ℝ), newmanKernel c u * Complex.exp (-z * u) := by
  have hs : 1 < (z + 1).re := by simpa
  have hz0 := Complex.ne_zero_of_re_pos hz
  have hs0 := Complex.ne_zero_of_one_lt_re hs
  have hsub := LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
    (LSeriesSummable_of_sum_norm_bigO_and_nonneg (newman_count_isBigO hc hupper) hc zero_le_one hs)
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    zeta_regular_log_deriv hs, add_sub_cancel_right] at hsub
  have he := (hcoeff (z + 1) hs).symm.trans hsub
  have hL : LSeries (fun n => (c n : ℂ)) (z + 1) =
      1 / z - deriv riemannZeta₁ (z + 1) / riemannZeta₁ (z + 1) + Z (z + 1) := by
    linear_combination he
  rw [newmanKernel_transform hc hupper hz, hL, newmanRegular]
  field_simp
  ring

end Colmez
