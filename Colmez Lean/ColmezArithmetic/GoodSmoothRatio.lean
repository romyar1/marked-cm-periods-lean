import ColmezArithmetic.GoodSmoothRoot

/-!
# Rigidified scalar comparisons over the original smooth ring
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Tate.FormalInverse

variable {I T : Type} [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {F G F' G' H : MvPowerSeries I ℂ_[p]}

def SmoothRatio (P : Parameters I T p) (F G : MvPowerSeries I ℂ_[p]) : Prop :=
  ∃ U : MvPowerSeries I ℂ_[p], U.constantCoeff = 1 ∧ U ∈ functions P.u P.zero ∧ F = U * G

namespace SmoothRatio

theorem refl (F : MvPowerSeries I ℂ_[p]) : SmoothRatio P F F :=
  ⟨1,map_one _,(functions P.u P.zero).one_mem,(one_mul _).symm⟩

theorem symm (h : SmoothRatio P F G) : SmoothRatio P G F := by
  obtain ⟨U,hU,hu,rfl⟩ := h
  refine ⟨U⁻¹,by simp [hU],SmoothChart.inverse P.zero hU hu,?_⟩
  rw [← mul_assoc,MvPowerSeries.inv_mul_cancel _ (by simp [hU]),one_mul]

theorem trans (h : SmoothRatio P F G) (k : SmoothRatio P G H) : SmoothRatio P F H := by
  obtain ⟨U,hU,hu,rfl⟩ := h
  obtain ⟨V,hV,hv,rfl⟩ := k
  exact ⟨U*V,by simp [hU,hV],(functions P.u P.zero).mul_mem hu hv,(mul_assoc ..).symm⟩

theorem mul (h : SmoothRatio P F G) (k : SmoothRatio P F' G') :
    SmoothRatio P (F * F') (G * G') := by
  obtain ⟨U,hU,hu,rfl⟩ := h
  obtain ⟨V,hV,hv,rfl⟩ := k
  exact ⟨U*V,by simp [hU,hV],(functions P.u P.zero).mul_mem hu hv,by ac_rfl⟩

theorem pow (h : SmoothRatio P F G) (n : ℕ) : SmoothRatio P (F ^ n) (G ^ n) := by
  obtain ⟨U,hU,hu,rfl⟩ := h
  exact ⟨U^n,by simp [hU],(functions P.u P.zero).pow_mem hu n,mul_pow ..⟩

theorem cancel (h : SmoothRatio P (F * H) (G * H)) (hH : H.constantCoeff = 1) :
    SmoothRatio P F G := by
  obtain ⟨U,hU,hu,he⟩ := h
  refine ⟨U,hU,hu,(MvPowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [hH]; exact isUnit_one : IsUnit H.constantCoeff)).mul_right_cancel ?_⟩
  rw [mul_assoc,he]

variable [Fintype I] [DecidableEq I] [DecidableEq T] {J : Matrix I T ℂ_[p]}

theorem root (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1) {n : ℕ}
    (hn : ‖(n : ℂ_[p])‖ = 1) (h : SmoothRatio P (F ^ n) (G ^ n))
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1) : SmoothRatio P F G := by
  obtain ⟨U,_,hu,he⟩ := h
  have hz : (F * G⁻¹).constantCoeff = 1 := by simp [hF,hG]
  refine ⟨F * G⁻¹,hz,smooth_of_power hj hj' hz hn ?_,?_⟩
  · rw [mul_pow,he,mul_assoc,← mul_pow,MvPowerSeries.mul_inv_cancel _ (by simp [hG]),
      one_pow,mul_one]
    exact hu
  rw [mul_assoc,MvPowerSeries.inv_mul_cancel _ (by simp [hG]),mul_one]

end SmoothRatio

end Colmez.Local.Good
