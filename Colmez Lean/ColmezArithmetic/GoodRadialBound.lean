import ColmezArithmetic.FixedIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A coefficient bound from a simultaneous rescaling
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Finset

variable {I K : Type} [Fintype I] [NormedField K]

theorem coeff_le_of_radial_integral {q : ℝ} (hq : 0 < q) {ρ : I → ℝ} {t : I → K}
    (ht : ∀ i, ‖t i‖ = q ^ (-ρ i)) {F : MvPowerSeries I K}
    (h : Integral (rescale t F)) (m : I →₀ ℕ) :
    ‖coeff m F‖ ≤ q ^ (∑ i, ρ i * (m i : ℝ)) := by
  have he : ‖m.prod (fun i k => t i ^ k)‖ = (q ^ (∑ i, ρ i * (m i : ℝ)))⁻¹ := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),norm_prod,
      Real.rpow_sum_of_pos hq,← prod_inv_distrib]
    simp only [norm_pow,ht,Real.rpow_neg hq.le,Real.rpow_mul_natCast hq.le,inv_pow]
  have hm := h m
  rw [coeff_rescale,norm_mul,he,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hq _),mul_one] at hm
  exact hm

end Colmez.Local.Good
