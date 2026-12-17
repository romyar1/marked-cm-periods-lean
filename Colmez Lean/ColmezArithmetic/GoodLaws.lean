import ColmezArithmetic.GoodAxis
import ColmezArithmetic.GoodLine
import ColmezArithmetic.GoodIdentity

/-!
# The individual pair restrictions inherit the global comparisons
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
    {F : MvPowerSeries I ℂ_[p]}

theorem restriction_rescale (hf : F.constantCoeff = 1) (i j : I) (x y : ℂ_[p]) :
    rescale (pair x y) (restriction F i j) =
      difference F (point i (C x * X false)) (point j (C y * X true)) := by
  rw [rescale_eq_subst,restriction_subst hf _ _ (by
    intro b; simp [MvPowerSeries.smul_eq_C_mul])]
  simp [pair,MvPowerSeries.smul_eq_C_mul]

theorem restriction_axes (hf : F.constantCoeff = 1) (i j : I) :
    VanishingAxes (restriction F i j) := by
  constructor
  · rw [restriction_rescale hf,map_one,map_zero,one_mul,zero_mul,point_zero,difference_comm]
    exact difference_zero hf (admissible_X _ _)
  · rw [restriction_rescale hf,map_one,map_zero,one_mul,zero_mul,point_zero]
    exact difference_zero hf (admissible_X _ _)

omit [Fintype I] in
theorem admissible_multiple (i : I) (b : Bool) (x : valRingCp p) :
    Admissible (point i (C (x : ℂ_[p]) * X b)) := by
  apply admissible_point i (by simp)
  apply (Integral.constant (mem_valRingCp.mp x.property)).mul
  intro d
  rw [coeff_X]; split <;> simp

theorem restriction_cube (hf : F.constantCoeff = 1) (h : Cubical F) (i j : I) :
    AxisCube (restriction F i j) := by
  intro x y
  simp only [restriction_rescale hf,map_one,one_mul,map_add,add_mul,point_add]
  constructor
  · exact h.add hf (admissible_multiple i false x) (admissible_multiple i false y)
      (admissible_X j true)
  · rw [difference_comm, difference_comm F (point i (X false)),difference_comm F (point i (X false))]
    exact h.add hf (admissible_multiple j true x) (admissible_multiple j true y)
      (admissible_X i false)

theorem restriction_adjoint (hf : F.constantCoeff = 1) {a b : I → ℂ_[p]} (h : Adjoint F a b)
    (i j : I) :
    Equivalent (rescale (pair (a i) 1) (restriction F i j))
      (rescale (pair 1 (b j)) (restriction F i j)) := by
  have he := h.compare hf (admissible_X i false) (admissible_X j true)
  rw [point_act,point_act] at he
  simpa only [restriction_rescale hf,map_one,one_mul] using he

end Colmez.Local.Good
