import ColmezArithmetic.GoodDoublingLog
import ColmezArithmetic.GoodDoubleUnique

/-!
# Constructing the formal exponential with its prescribed tangent map
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary Tate.FormalInverse

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {D : T → MvPowerSeries T ℂ_[p]} {L : I → MvPowerSeries T ℂ_[p]}
    {u : T → MvPowerSeries I ℂ_[p]}

theorem exp_double (hd : ∀ t, (D t).constantCoeff = 0)
    (hL : ∀ i, (L i).constantCoeff = 0) (hl : ∀ i, (L i).subst D = C 2 * L i)
    (hu : ∀ t, (u t).constantCoeff = 0) (huL : ∀ t, (u t).subst L = X t)
    (hLu : ∀ i, (L i).subst u = X i) (t : T) :
    (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t) := by
  have he : conj L u D = (fun _ : I => (2 : ℂ_[p])) • (X : I → MvPowerSeries I ℂ_[p]) := by
    funext i
    rw [conj,hl,subst_mul (hasSubst_of_constantCoeff_zero hu),subst_C,hLu,
      Pi.smul_apply',MvPowerSeries.smul_eq_C_mul]
  have h := subst_conj hL hu huL hd (u t)
  rw [huL,subst_X (hasSubst_of_constantCoeff_zero hd),he,← rescale_eq_subst] at h
  rw [h,subst_subst_cancel hL hu hLu]

variable [DecidableEq I] [DecidableEq T]

theorem exp_with_tangent (hd : ∀ t, (D t).constantCoeff = 0)
    (hj : ∀ t j, coeff (Finsupp.single j 1) (D t) = if j = t then 2 else 0)
    {J : Matrix T I ℂ_[p]} {V : Matrix I T ℂ_[p]} (hV : V * J = 1) (hV' : J * V = 1) :
    ∃ (u : T → MvPowerSeries I ℂ_[p]) (L : I → MvPowerSeries T ℂ_[p]),
      (∀ t, (u t).constantCoeff = 0) ∧ jac u = J ∧
      (∀ i, (L i).constantCoeff = 0) ∧ (∀ i, (L i).subst D = C 2 * L i) ∧
      (∀ t, (u t).subst L = X t) ∧
      ∀ t, (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t) := by
  obtain ⟨L,hL,hV₀,hl⟩ := log_with_tangent hd hj V
  obtain ⟨u,hu,hj',hLu,huL⟩ := exists_inverse hL (J' := J) (by rw [hV₀,hV]) (by rw [hV₀,hV'])
  exact ⟨u,L,hu,hj',hL,hl,huL,exp_double hd hL hl hu huL hLu⟩

end Colmez.Local.Good
