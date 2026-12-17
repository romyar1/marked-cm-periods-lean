import ColmezArithmetic.FixedIntegral
import Mathlib.Data.Finsupp.Weight

/-!
# The two strict ranges of block degrees

Rescaling a block multiplies each coefficient by the corresponding
power of the scalar. On the range r < s, rescaling the second block
therefore contracts relative to rescaling the first block.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ K : Type} [DecidableEq σ] [NormedField K] [IsUltrametricDist K]
    {F G : MvPowerSeries σ K} (r s : σ → ℕ) {u t : K}

/-- For a block of variables the weight r is its indicator function. -/
def scale (a : K) : MvPowerSeries σ K →+* MvPowerSeries σ K := rescale (fun i => a ^ r i)

def gap : (σ →₀ ℕ) →+ ℤ :=
  (Nat.castAddMonoidHom ℤ).comp (Finsupp.weight s) -
  (Nat.castAddMonoidHom ℤ).comp (Finsupp.weight r)

omit [DecidableEq σ] [IsUltrametricDist K] in
theorem coeff_scale (a : K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (scale r a F) = a ^ (d.weight r) * coeff d F := by
  simp only [scale, coeff_rescale, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
    smul_eq_mul, ← pow_mul, ← prod_pow_eq_pow_sum]
  simp [Nat.mul_comm]

omit [DecidableEq σ] [IsUltrametricDist K] in
@[simp] theorem scale_origin (a : K) (F : MvPowerSeries σ K) :
    (scale r a F).constantCoeff = F.constantCoeff := rescale_origin _ _

omit [DecidableEq σ] in
theorem gap_apply (d : σ →₀ ℕ) : gap r s d = (d.weight s : ℤ) - d.weight r := rfl

omit [DecidableEq σ] in
theorem gap_swap : gap s r = -gap r s := by rw [gap, gap, neg_sub]

omit [DecidableEq σ] [IsUltrametricDist K] in
theorem Integral.smaller (h : Integral (scale r u F)) (ht : ‖t‖ ≤ ‖u‖) :
    Integral (scale r t F) := by
  intro d
  have hh := h d
  rw [coeff_scale, norm_mul, norm_pow] at hh ⊢
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht _)
    (norm_nonneg _)).trans hh

theorem positive_integral (hF : F.constantCoeff = 1) (hu₀ : 0 < ‖u‖) (hu : ‖u‖ < 1)
    (h : Equivalent (scale r u F) (scale s u F)) :
    Integral (scale r u (cancelPositive (gap r s) F)) := by
  have he := h.cancel (gap r s) (by simp [hF])
  unfold scale at he
  rw [cancel_rescale _ hF, cancel_rescale _ hF] at he
  apply he.contract (by simp)
  intro d hd
  change coeff d (scale s u _) = 0 ∨ ‖coeff d (scale s u _)‖ < ‖coeff d (scale r u _)‖
  rw [coeff_scale, coeff_scale]
  by_cases hz : coeff d (cancelPositive (gap r s) F) = 0
  · exact Or.inl (mul_eq_zero_of_right _ hz)
  have hw : 0 < gap r s d := lt_of_not_ge fun hh => hz (cancel_positive _ _ _ hd hh)
  rw [gap_apply, sub_pos, Int.ofNat_lt] at hw
  right
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hu₀ hu hw) (norm_pos_iff.mpr hz)

/-- Either strict range becomes integral after scaling the first block,
including the range in which it has larger degree. -/
theorem negative_integral (hF : F.constantCoeff = 1) (hu₀ : 0 < ‖u‖) (hu : ‖u‖ < 1)
    (h : Equivalent (scale r u F) (scale s u F)) :
    Integral (scale r u (cancelPositive (-gap r s) F)) := by
  rw [← gap_swap]
  have he := positive_integral s r hF hu₀ hu h.symm
  intro d
  have hh := he d
  rw [coeff_scale, norm_mul, norm_pow] at hh ⊢
  by_cases hz : d = 0
  · subst d; simp
  by_cases hd : 0 < gap s r d
  · rw [gap_apply, sub_pos, Int.ofNat_lt] at hd
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu₀.le hu.le hd.le)
      (norm_nonneg _)).trans hh
  · rw [cancel_positive _ _ _ hz (le_of_not_gt hd), norm_zero, mul_zero]
    exact zero_le_one

end Colmez.Local.Fixed
