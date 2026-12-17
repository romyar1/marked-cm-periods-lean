import ColmezArithmetic.GoodSmoothPull
import ColmezArithmetic.GoodSplitJacobian

/-!
# Recovering parameters by an integral formal inverse
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Tate.FormalInverse

variable {I T S : Type} [Fintype T] [DecidableEq T] [Fintype S]
    {p : ℕ} [Fact p.Prime] {D : S → MvPowerSeries I ℂ_[p]}
    {hd : ∀ x, (D x).constantCoeff = 0} {W : T → MvPowerSeries I ℂ_[p]}

/-- If integral functions with Jacobian equal to the identity
are smooth in the factor coordinates, so are the input variables. -/
theorem smooth_of_jac_eq_one (hW : ∀ x, (W x).constantCoeff = 0)
    {F : T → MvPowerSeries T (valRingCp p)}
    (h₀ : ∀ x, (F x).constantCoeff = 0) (h₁ : jac F = 1)
    (hf : ∀ x, (seriesToCp (F x)).subst W ∈ functions D hd) (x : T) :
    W x ∈ functions D hd := by
  obtain ⟨G,_,_,_,hG⟩ := exists_inverse_of_jac_eq_one h₀ h₁
  let A := fun i => seriesToCp (F i)
  have ha : ∀ i, (A i).constantCoeff = 0 := fun i => by simp [A,seriesToCp,h₀]
  have hx : (X x : MvPowerSeries T ℂ_[p]) ∈ functions A ha := by
    refine (mem_iff _ _).mpr ⟨G x,?_⟩
    have he := congrArg seriesToCp (hG x)
    simpa only [A,seriesToCp,MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero h₀),
      MvPowerSeries.map_X] using he
  simpa only [subst_X (hasSubst_of_constantCoeff_zero hW)] using smooth_substitution hW hf hx

omit [DecidableEq T] in
theorem smooth_linear {A : S → MvPowerSeries T (valRingCp p)} (hA : ∀ x, (A x).constantCoeff = 0)
    (hW : ∀ x, (W x).constantCoeff = 0)
    (ha : ∀ x, (seriesToCp (A x)).subst W = D x)
    (L : Matrix T S (valRingCp p)) (x : T) :
    (seriesToCp (linComb L A x)).subst W ∈ functions D hd := by
  refine (mem_iff _ _).mpr ⟨linComb L X x,?_⟩
  have h : (linComb L X x).subst A = linComb L A x := by
    rw [subst_linComb (hasSubst_of_constantCoeff_zero hA)]
    simp only [subst_X (hasSubst_of_constantCoeff_zero hA)]
  have hm : seriesToCp ((linComb L X x).subst A) =
      (seriesToCp (linComb L X x)).subst (fun i => seriesToCp (A i)) :=
    MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hA) _
  have hz : ∀ i, (seriesToCp (A i)).constantCoeff = 0 := fun i => by simp [seriesToCp,hA]
  rw [← h,hm,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz)
    (hasSubst_of_constantCoeff_zero hW)]
  simp only [ha]

end Colmez.Local.Good
