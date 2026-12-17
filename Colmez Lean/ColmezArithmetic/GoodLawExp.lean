import ColmezArithmetic.GoodIntegralLaw
import ColmezArithmetic.GoodAdditionDouble
import ColmezArithmetic.GoodDoublingExp

/-!
# The exponential of the integral law in a prescribed tangent basis
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse

variable {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    {p : ℕ} [Fact p.Prime] (H : IntegralLaw T p)

theorem IntegralLaw.exists_exponential {J : Matrix T I ℂ_[p]} {V : Matrix I T ℂ_[p]}
    (hV : V * J = 1) (hV' : J * V = 1) :
    ∃ u : T → MvPowerSeries I ℂ_[p], (∀ t, (u t).constantCoeff = 0) ∧ jac u = J ∧
      (∀ t, (H.dbl t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t)) ∧
      ∀ t, (H.add t).subst (triple u) = pull 1 1 0 (u t) := by
  obtain ⟨u,L,hu,hj,hL,hl,huL,he⟩ := exp_with_tangent H.dbl_zero H.dbl_linear hV hV'
  exact ⟨u,hu,hj,he,logarithmic_addition hu H.dbl_zero H.add_zero hL hl huL he
    H.dbl_add H.add_linear⟩

theorem integral_subst_injective {u : T → MvPowerSeries I ℂ_[p]}
    (hu : ∀ t, (u t).constantCoeff = 0) {V : Matrix I T ℂ_[p]}
    (hj : V * jac u = 1) (hj' : jac u * V = 1) :
    Function.Injective (fun f : MvPowerSeries T (valRingCp p) => (seriesToCp f).subst u) := by
  obtain ⟨L,hL,_,hul,_⟩ := exists_inverse hu hj' hj
  intro f g h
  have he : seriesToCp f = seriesToCp g := (subst_injective hu hL hul) h
  ext m
  have hc := congrArg (coeff m) he
  rw [seriesToCp,coeff_map,coeff_map] at hc
  exact hc

end Colmez.Local.Good
