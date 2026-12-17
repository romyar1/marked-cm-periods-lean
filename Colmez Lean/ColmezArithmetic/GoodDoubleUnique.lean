import ColmezArithmetic.GoodDoubleRigidity

/-!
# Uniqueness in one or several variables from the equation for multiplication by two
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary Tate.FormalInverse

variable {I T S : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {D : T → MvPowerSeries T ℂ_[p]} {L : I → MvPowerSeries T ℂ_[p]}
    {u : T → MvPowerSeries I ℂ_[p]} {F G : T → MvPowerSeries S ℂ_[p]}

omit [Fintype I] in
theorem double_linearize (hd : ∀ t, (D t).constantCoeff = 0)
    (hl : ∀ i, (L i).subst D = C 2 * L i) (hf : ∀ t, (F t).constantCoeff = 0)
    (he : ∀ t, (D t).subst F = rescale (fun _ => (2 : ℂ_[p])) (F t)) (i : I) :
    rescale (fun _ => (2 : ℂ_[p])) ((L i).subst F) = C 2 * (L i).subst F := by
  have hs := hasSubst_of_constantCoeff_zero hf
  rw [rescale_subst hf,← funext he,← subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero hd) hs,hl,subst_mul hs,subst_C]

theorem double_unique (hd : ∀ t, (D t).constantCoeff = 0)
    (hL : ∀ i, (L i).constantCoeff = 0) (hl : ∀ i, (L i).subst D = C 2 * L i)
    (huL : ∀ t, (u t).subst L = X t)
    (hf : ∀ t, (F t).constantCoeff = 0) (hg : ∀ t, (G t).constantCoeff = 0)
    (he : ∀ t, (D t).subst F = rescale (fun _ => (2 : ℂ_[p])) (F t))
    (he' : ∀ t, (D t).subst G = rescale (fun _ => (2 : ℂ_[p])) (G t))
    (hj : jac F = jac G) : F = G := by
  have h₁ : jac (fun i => (L i).subst F) = jac (fun i => (L i).subst G) := by
    rw [jac_subst hL hf,jac_subst hL hg,hj]
  have h (i : I) : (L i).subst F = (L i).subst G := by
    refine double_rigid ?_ (fun j => congrArg (fun M => M i j) h₁)
      (double_linearize hd hl hf he i) (double_linearize hd hl hg he' i)
    rw [origin_subst _ hf,origin_subst _ hg]
  funext t
  have hs := hasSubst_of_constantCoeff_zero hL
  have heq := congrArg (fun W => (u t).subst W) (funext h)
  rw [← subst_comp_subst_apply hs (hasSubst_of_constantCoeff_zero hf),
      ← subst_comp_subst_apply hs (hasSubst_of_constantCoeff_zero hg),huL,subst_X
      (hasSubst_of_constantCoeff_zero hf),subst_X (hasSubst_of_constantCoeff_zero hg)] at heq
  exact heq

end Colmez.Local.Good
