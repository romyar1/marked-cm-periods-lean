import ColmezArithmetic.GoodAdditionLinear
import ColmezArithmetic.GoodDoubleUnique

/-!
# The group law in logarithmic coordinates from commutation with doubling
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {u : T → MvPowerSeries I ℂ_[p]} {A : T → MvPowerSeries (Triple T) ℂ_[p]}
    {D : T → MvPowerSeries T ℂ_[p]} {L : I → MvPowerSeries T ℂ_[p]}

theorem triple_comp (hu : ∀ t, (u t).constantCoeff = 0) (i : Triple T) :
    (triple D i).subst (triple u) = ((D i.2).subst u).subst (block i.1) := by
  rw [triple,subst_comp_subst_apply (block_subst _) (hasSubst_of_constantCoeff_zero
    (triple_zero hu)),subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu) (block_subst _)]
  simp only [block,subst_X (hasSubst_of_constantCoeff_zero (triple_zero hu))]
  rfl

theorem triple_double (hu : ∀ t, (u t).constantCoeff = 0)
    (he : ∀ t, (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t)) (i : Triple T) :
    (triple D i).subst (triple u) = rescale (fun _ => (2 : ℂ_[p])) (triple u i) := by
  rw [triple_comp hu,he]
  exact (block_scale (fun _ => (2 : ℂ_[p])) _ _).symm

theorem transformed_law_double (hu : ∀ t, (u t).constantCoeff = 0)
    (hd : ∀ t, (D t).constantCoeff = 0) (ha : ∀ t, (A t).constantCoeff = 0)
    (he : ∀ t, (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t))
    (hc : ∀ t, (D t).subst A = (A t).subst (triple D)) (t : T) :
    (D t).subst (fun j => (A j).subst (triple u)) =
      rescale (fun _ => (2 : ℂ_[p])) ((A t).subst (triple u)) := by
  have hs := hasSubst_of_constantCoeff_zero (triple_zero hu)
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) hs,hc,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (triple_zero hd)) hs,
    rescale_subst (triple_zero hu),funext (triple_double hu he)]

theorem pull_double (hu : ∀ t, (u t).constantCoeff = 0)
    (he : ∀ t, (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t)) (t : T) :
    (D t).subst (fun j => pull 1 1 0 (u j)) =
      rescale (fun _ => (2 : ℂ_[p])) (pull 1 1 0 (u t)) := by
  have h : (D t).subst (fun j => pull 1 1 0 (u j)) = pull 1 1 0 ((D t).subst u) := by
    simp only [pull,substAlgHom_apply]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu)
      (hasSubst_of_constantCoeff_zero (linear_zero _ _ _))]
  rw [h,he]
  exact (rescale_pull (fun _ => (2 : ℂ_[p])) _ _ _ _).symm

theorem logarithmic_addition (hu : ∀ t, (u t).constantCoeff = 0)
    (hd : ∀ t, (D t).constantCoeff = 0) (ha : ∀ t, (A t).constantCoeff = 0)
    (hL : ∀ i, (L i).constantCoeff = 0) (hl : ∀ i, (L i).subst D = C 2 * L i)
    (huL : ∀ t, (u t).subst L = X t)
    (he : ∀ t, (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t))
    (hc : ∀ t, (D t).subst A = (A t).subst (triple D))
    (hj : jac A = jac (linear (1 : T → ℂ_[p]) 1 0)) (t : T) :
    (A t).subst (triple u) = pull 1 1 0 (u t) := by
  exact congrFun (double_unique hd hL hl huL
    (fun j => (origin_subst _ (triple_zero hu) _).trans (ha j))
    (fun j => (pull_origin 1 1 0 _).trans (hu j))
    (transformed_law_double hu hd ha he hc) (pull_double hu he) (addition_jacobian hu ha hj)) t

end Colmez.Local.Good
