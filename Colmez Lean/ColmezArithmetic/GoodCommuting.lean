import ColmezArithmetic.GoodInverse

/-!
# Integral exponential maps from the functional equation for multiplication
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed

variable {K I T : Type} [NormedField K] [IsUltrametricDist K]

private theorem contraction {c a b : K} {n : ℕ} (hc : c ≠ 0) (hc' : ‖c‖ < 1)
    (hn : 1 < n) (hb : ‖b‖ ≤ 1) (he : c * b = c^n * a - c * a) :
    ‖a‖ ≤ 1 := by
  by_contra! ha
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h₁ : ‖c^n * a‖ < ‖c * a‖ := by
    rw [norm_mul,norm_pow,norm_mul]
    apply mul_lt_mul_of_pos_right _ (zero_lt_one.trans ha)
    simpa using pow_right_strictAnti₀ hp hc' hn
  have h₂ : ‖-(c * b)‖ < ‖c * a‖ := by
    rw [norm_neg,norm_mul,norm_mul]
    exact mul_lt_mul_of_pos_left (hb.trans_lt ha) hp
  have hu := IsUltrametricDist.norm_add_le_max (c^n * a) (-(c * b))
  rw [he,← sub_eq_add_neg,sub_sub_cancel] at hu
  rw [he] at h₂
  exact (max_lt h₁ h₂).not_ge hu

variable [Fintype T] {c : K} {A : T → MvPowerSeries I K} {W : T → MvPowerSeries T K}

/-- A formal map taking scalar multiplication by c to the
endomorphism cW is integral if its tangent is integral and W has
integral coefficients and identity tangent. The input and output
index sets can differ, in particular the source can be one axis. -/
theorem integral_of_commuting (hc : c ≠ 0) (hc' : ‖c‖ < 1)
    (ha : ∀ i, (A i).constantCoeff = 0)
    (ht : ∀ i (m : I →₀ ℕ), m.degree ≤ 1 → ‖coeff m (A i)‖ ≤ 1)
    (hw : ∀ i, Integral (W i))
    (hl : ∀ i (m : T →₀ ℕ), m.degree ≤ 1 → coeff m (W i - X i) = 0)
    (he : ∀ i, C c * (W i).subst A = rescale (fun _ => c) (A i)) :
    ∀ i, Integral (A i) := by
  classical
  intro i d
  induction d using WellFoundedLT.induction generalizing i with
  | ind d ih =>
    rcases le_or_gt d.degree 1 with hd | hd
    · exact ht i d hd
    have hw' : Integral (W i - X i) := by
      intro m
      rw [map_sub,sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_neg]
      apply max_le (hw i _)
      rw [coeff_X]; split <;> simp
    have hb := below_subst (d := d) ha (fun j a h => ih a h j) hw' (hl i)
    apply contraction hc hc' hd hb
    have hs := hasSubst_of_constantCoeff_zero ha
    have he' := congrArg (coeff d) (he i)
    rw [coeff_C_mul,coeff_rescale] at he'
    rw [subst_sub hs,subst_X hs,map_sub,mul_sub,he']
    simp only [Finsupp.prod,Finsupp.degree_apply,Finset.prod_pow_eq_pow_sum]

end Colmez.Local.Good
