import ColmezArithmetic.GoodWildTangent
import ColmezArithmetic.GoodSmoothPull
import ColmezArithmetic.GoodFormalTransition

/-!
# Restricting the transverse derivative of a smooth power series to the third axis
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {u : T → MvPowerSeries I ℂ_[p]} {hu : ∀ i, (u i).constantCoeff = 0}

theorem first_axis_coefficient (v : MvPowerSeries I ℂ_[p]) (i : I) :
    restrictZ (pderiv (0,i) (v.subst (block 0))) = C (coeff (Finsupp.single i 1) v) := by
  have hh : v.subst (block 0) = pull 1 0 0 v := by
    rw [pull,substAlgHom_apply]
    congr 1
    funext j
    simp [block,linear]
  rw [hh,pull_derivative_X,Pi.one_apply,map_one,one_mul,restrict_zero,coeff_first]

omit [Fintype T] in
theorem block_derivative_zero (v : MvPowerSeries I ℂ_[p]) {k : Fin 3} (hk : k ≠ 0) (i : I) :
    pderiv (0,i) (v.subst (block (R := ℂ_[p]) k)) = 0 := by
  classical
  rw [pderiv_subst (block_subst _)]
  simp [block,hk]

theorem transverse_derivative (hJ : ∀ t i, ‖jac u t i‖ ≤ 1)
    {F : MvPowerSeries (Triple I) ℂ_[p]} (h : F ∈ functions (triple u) (triple_zero hu))
    (i : I) : restrictZ (pderiv (0,i) F) ∈ functions u hu := by
  obtain ⟨g,rfl⟩ := (mem_iff _ _).mp h
  rw [pderiv_subst (hasSubst_of_constantCoeff_zero (triple_zero hu)),map_sum]
  refine (functions u hu).sum_mem fun j _ => ?_
  rw [map_mul]
  apply (functions u hu).mul_mem
  · refine SmoothChart.restrict hu _ ((mem_iff _ _).mpr ⟨pderiv j g,?_⟩)
    rw [seriesToCp,map_pderiv]
  rw [triple]
  by_cases hj : j.1 = 0
  · rw [hj,first_axis_coefficient]
    exact constant u hu (hJ j.2 i)
  rw [block_derivative_zero _ hj,map_zero]
  exact (functions u hu).zero_mem

theorem invariant_of_translated (hJ : ∀ t i, ‖jac u t i‖ ≤ 1)
    (ha : ∀ t, pull 1 0 1 (u t) ∈ functions (triple u) (triple_zero hu))
    (t : T) (i : I) : pderiv i (u t) ∈ functions u hu := by
  have hd := transverse_derivative (hu := hu) hJ (ha t) i
  rw [pull_derivative_X,Pi.one_apply,map_one,one_mul,restrict_one] at hd
  exact hd

end Colmez.Local.Good
