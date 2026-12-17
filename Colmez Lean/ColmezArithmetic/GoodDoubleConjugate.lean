import ColmezArithmetic.GoodDoubleRigidity

/-!
# Rigidity of a formal CM action in exponential coordinates
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Tate.FormalInverse

variable {I T : Type} {p : ℕ} [Fact p.Prime] {a : I → ℂ_[p]}

theorem rigid_diagonal [DecidableEq I] {W : I → MvPowerSeries I ℂ_[p]}
    (hw : ∀ i, (W i).constantCoeff = 0) (hj : jac W = Matrix.diagonal a)
    (h : ∀ i, rescale (fun _ => (2 : ℂ_[p])) (W i) = C 2 * W i) :
    W = a • X := by
  funext i
  apply double_rigid _ _ (h i)
  · simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul]
    rw [rescale_eq_subst,subst_mul (HasSubst.smul_X _),subst_C,subst_X (HasSubst.smul_X _)]
    simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul]
    ring
  · simp [hw,Pi.smul_apply',MvPowerSeries.smul_eq_C_mul]
  intro j
  rw [← jac_apply,hj,Matrix.diagonal_apply,Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,
    coeff_C_mul,coeff_X]
  simp [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0),eq_comm]

variable [Fintype I] [Fintype T] {u : T → MvPowerSeries I ℂ_[p]} {L : I → MvPowerSeries T ℂ_[p]}
    {D F : T → MvPowerSeries T ℂ_[p]}

omit [Fintype I] in
theorem conj_double (hu : ∀ i, (u i).constantCoeff = 0) (hd : ∀ i, (D i).constantCoeff = 0)
    (hLu : ∀ i, (L i).subst u = X i)
    (hD : ∀ t, (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t)) :
    conj L u D = (fun _ : I => (2 : ℂ_[p])) • (X : I → MvPowerSeries I ℂ_[p]) := by
  funext i
  rw [conj,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hd)
    (hasSubst_of_constantCoeff_zero hu),funext hD,← rescale_subst hu,hLu,
    rescale_eq_subst,subst_X (HasSubst.smul_X _)]

theorem conj_commutes_double (hu : ∀ i, (u i).constantCoeff = 0)
    (hL : ∀ i, (L i).constantCoeff = 0) (hd : ∀ i, (D i).constantCoeff = 0)
    (hf : ∀ i, (F i).constantCoeff = 0) (hLu : ∀ i, (L i).subst u = X i)
    (huL : ∀ t, (u t).subst L = X t)
    (hD : ∀ t, (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t))
    (hc : ∀ t, (D t).subst F = (F t).subst D) (i : I) :
    rescale (fun _ => (2 : ℂ_[p])) (conj L u F i) = C 2 * conj L u F i := by
  have he := congrArg (conj L u) (funext hc)
  rw [conj_comp hL hu huL hd hf,conj_comp hL hu huL hf hd,conj_double hu hd hLu hD] at he
  have hw := hasSubst_of_constantCoeff_zero (constantCoeff_conj hL hu hf)
  rw [rescale_eq_subst,← congrFun he i]
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul hw,subst_C,subst_X hw]

end Colmez.Local.Good
