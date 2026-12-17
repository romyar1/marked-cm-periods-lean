import ColmezArithmetic.GoodWildLift
import Lib.GroupScheme.Tate.FormalInverse

/-!
# Formal sections of rectangular coordinate systems
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Tate.FormalInverse

variable {p : ℕ} [Fact p.Prime] {I T : Type} [Fintype I] [Fintype T] [DecidableEq T]
    {D : T → MvPowerSeries I ℂ_[p]}

/-- A split surjection on tangent spaces has a formal section.
The ambient and factor dimensions may differ. -/
theorem split_of_right_inverse (ho : ∀ x, (D x).constantCoeff = 0)
    {J : Matrix I T ℂ_[p]} (hJ : jac D * J = 1) : SplitCoordinates D := by
  let L := linComb J (X : T → MvPowerSeries T ℂ_[p])
  have hL : ∀ i, (L i).constantCoeff = 0 := constantCoeff_linComb J constantCoeff_X
  have h₀ : ∀ x, ((D x).subst L).constantCoeff = 0 := fun x =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hL) hL (ho x)
  have h₁ : jac (fun x => (D x).subst L) = 1 := by
    rw [jac_subst ho hL,show jac L = J by unfold L; rw [jac_linComb,jac_X,Matrix.mul_one]]
    exact hJ
  obtain ⟨B,hb,_,he⟩ := exists_rightInverse_of_jac_eq_one h₀ h₁
  refine ⟨ho,fun i => (L i).subst B,?_,?_⟩
  · exact fun i => constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hb) hb (hL i)
  intro x
  simpa only [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hL)
    (hasSubst_of_constantCoeff_zero hb)] using he x

end Colmez.Local.Good
