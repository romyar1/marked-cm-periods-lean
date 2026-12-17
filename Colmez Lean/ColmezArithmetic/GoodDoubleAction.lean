import ColmezArithmetic.GoodDoubleConjugate
import ColmezArithmetic.GoodSmoothNatural

/-!
# Identifying smooth endomorphisms from their tangent maps and commutation with doubling
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    {p : ℕ} [Fact p.Prime] {a : I → ℂ_[p]} {u : T → MvPowerSeries I ℂ_[p]}
    {D F : T → MvPowerSeries T ℂ_[p]} {J : Matrix I T ℂ_[p]}

/-- Over a field of characteristic zero, an endomorphism commuting
with doubling and having the prescribed action on the tangent space
must agree with that action in logarithmic coordinates. -/
theorem action_of_double (hu : ∀ t, (u t).constantCoeff = 0)
    (hj : J * jac u = 1) (hj' : jac u * J = 1)
    (hD : ∀ t, (D t).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t))
    (hf : ∀ t, (F t).constantCoeff = 0)
    (hc : ∀ t, (D t).subst F = (F t).subst D)
    (ha : jac F * jac u = jac u * Matrix.diagonal a) (t : T) :
    (F t).subst u = rescale a (u t) := by
  obtain ⟨L,hL,hjL,huL,hLu⟩ := exists_inverse hu hj' hj
  have hd (t : T) : (D t).constantCoeff = 0 := by
    rw [← origin_subst u hu,hD]
    simp [hu]
  have he : jac (conj L u F) = Matrix.diagonal a := by
    rw [jac_conj hL hu hf,hjL,Matrix.mul_assoc,ha,← Matrix.mul_assoc,hj,Matrix.one_mul]
  have h := rigid_diagonal (constantCoeff_conj hL hu hf) he
    (conj_commutes_double hu hL hd hf hLu huL hD hc)
  have hw := subst_conj hL hu huL hf (u t)
  rw [huL,subst_X (hasSubst_of_constantCoeff_zero hf),h,← rescale_eq_subst] at hw
  rw [hw,subst_subst_cancel hL hu hLu]

/-- A single smooth endomorphism written in the original integral
parameters, before identifying the full series in Lie coordinates. -/
def FormalOperator (u : T → MvPowerSeries I ℂ_[p]) (a : I → ℂ_[p]) : Prop :=
  ∃ (D F : T → MvPowerSeries T (valRingCp p)),
    (∀ t, (seriesToCp (D t)).subst u = rescale (fun _ => (2 : ℂ_[p])) (u t)) ∧
    (∀ t, (F t).constantCoeff = 0) ∧
    (∀ t, (D t).subst F = (F t).subst D) ∧
    (jac F).map (valRingCp p).subtype * jac u = jac u * Matrix.diagonal a

variable {P : Parameters I T p}

theorem FormalOperator.smooth (h : FormalOperator P.u a)
    (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1) : SmoothAction P a := by
  obtain ⟨D,F,hD,hf,hc,ha⟩ := h
  have hd (t : T) : (D t).constantCoeff = 0 := by
    apply Subtype.ext
    change (seriesToCp (D t)).constantCoeff = 0
    rw [← origin_subst P.u P.zero,hD]
    simp [P.zero]
  intro t
  refine (mem_iff P.u P.zero).mpr ⟨F t,?_⟩
  refine action_of_double (F := fun i => seriesToCp (F i)) (D := fun i => seriesToCp (D i))
    P.zero hj hj' hD (fun i => by simp [seriesToCp,hf]) ?_ ?_ t
  · intro i
    have he := congrArg seriesToCp (hc i)
    simpa only [seriesToCp,map_subst (hasSubst_of_constantCoeff_zero hf),
      map_subst (hasSubst_of_constantCoeff_zero hd)] using he
  have he : jac (fun i => seriesToCp (F i)) = (jac F).map (valRingCp p).subtype := by
    ext i j
    simp only [jac_apply,seriesToCp,coeff_map,Matrix.map_apply]
  rwa [he]

end Colmez.Local.Good
