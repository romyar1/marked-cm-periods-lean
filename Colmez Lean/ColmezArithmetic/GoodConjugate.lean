import ColmezArithmetic.GoodInverse
import ColmezArithmetic.GoodRescale

/-!
# Transport of the strict inverse under simultaneous scaling of both charts
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {t : I → ℂ_[p]}
    {A H : I → MvPowerSeries I ℂ_[p]}

def conjugated (t : I → ℂ_[p]) (A : I → MvPowerSeries I ℂ_[p]) (i : I) :
    MvPowerSeries I ℂ_[p] := C (t i)⁻¹ * rescale t (A i)

omit [Fintype I] in
theorem conjugated_zero (ha : ∀ i, (A i).constantCoeff = 0) (i : I) :
    constantCoeff (conjugated t A i) = 0 := by simp [conjugated,ha]

omit [Fintype I] in
theorem conjugated_strict (hh : ∀ i (m : I →₀ ℕ), m.degree ≤ 1 → coeff m (H i) = 0)
    (i : I) (m : I →₀ ℕ) (hm : m.degree ≤ 1) : coeff m (conjugated t H i) = 0 := by
  rw [conjugated,coeff_C_mul,coeff_rescale,hh i m hm,mul_zero,mul_zero]

theorem cancel_scale (ht : ∀ i, t i ≠ 0) (ha : ∀ i, (A i).constantCoeff = 0)
    (G : MvPowerSeries I ℂ_[p]) :
    (rescale t G).subst (conjugated t A) = rescale t (G.subst A) := by
  have hb := hasSubst_of_constantCoeff_zero (conjugated_zero (t := t) ha)
  rw [rescale_subst ha,rescale_eq_subst,subst_comp_subst_apply (HasSubst.smul_X _) hb]
  congr 1
  funext i
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul hb,subst_C,subst_X hb]
  rw [conjugated,← mul_assoc,← map_mul,mul_inv_cancel₀ (ht i),map_one,one_mul]

theorem conjugated_identity (ht : ∀ i, t i ≠ 0) (ha : ∀ i, (A i).constantCoeff = 0)
    (he : ∀ i, A i + (H i).subst A = X i) (i : I) :
    conjugated t A i + (conjugated t H i).subst (conjugated t A) = X i := by
  have hb := hasSubst_of_constantCoeff_zero (conjugated_zero (t := t) ha)
  rw [conjugated,conjugated,subst_mul hb,subst_C,cancel_scale ht ha,
    ← mul_add,← map_add,he,rescale_eq_subst,subst_X (HasSubst.smul_X _)]
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul]
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (ht _),map_one,one_mul]

theorem integral_scaled_parameters (ht : ∀ i, t i ≠ 0) (hu : ∀ i, ‖t i‖ ≤ 1)
    (ha : ∀ i, (A i).constantCoeff = 0) (he : ∀ i, A i + (H i).subst A = X i)
    (hh : ∀ i (m : I →₀ ℕ), m.degree ≤ 1 → coeff m (H i) = 0)
    (hi : ∀ i, Integral (conjugated t H i)) (i : I) : Integral (rescale t (A i)) := by
  classical
  have hx : ∀ i : I, Integral (X i : MvPowerSeries I ℂ_[p]) := by
    intro j d; rw [coeff_X]; split <;> simp
  have h := strict_integral (conjugated_zero ha) hx hi (conjugated_strict hh)
    (conjugated_identity ht ha he) i
  have hk := (Integral.constant (hu i)).mul h
  rwa [conjugated,← mul_assoc,← map_mul,mul_inv_cancel₀ (ht _),map_one,one_mul] at hk

end Colmez.Local.Good
