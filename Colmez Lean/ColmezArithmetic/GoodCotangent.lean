import ColmezArithmetic.GoodSmoothInverse

/-!
# Integral cotangent generators of a formal direct factor
-/

noncomputable section
namespace Colmez.Local.Good

section

open New MvPowerSeries SmoothChart Ordinary Tate.FormalInverse

variable {I T S : Type} [Fintype T] [DecidableEq T] [Fintype S] {p : ℕ} [Fact p.Prime]
    {D : S → MvPowerSeries I ℂ_[p]} {W : T → MvPowerSeries I ℂ_[p]}
    {hd : ∀ x, (D x).constantCoeff = 0}
    {A : S → MvPowerSeries T (valRingCp p)} {R : T → MvPowerSeries T (valRingCp p)}

/-- Suppose R acts as the identity on W and A evaluated on W
is D. If the rows of the Jacobian of R lie in the integral span of
the rows of the Jacobian of A, then W is smooth in D. -/
theorem smooth_of_cotangent (hW : ∀ i, (W i).constantCoeff = 0)
    (hR : ∀ i, (seriesToCp (R i)).subst W = W i)
    (hA : ∀ x, (seriesToCp (A x)).subst W = D x)
    (L : Matrix T S (valRingCp p)) (hL : jac R = L * jac A)
    (i : T) : W i ∈ functions D hd := by
  let F := fun i => X i - R i + linComb L A i
  have ha : ∀ x, (A x).constantCoeff = 0 := by
    intro x
    have he := congrArg constantCoeff (hA x)
    rw [origin_subst _ hW,hd] at he
    exact Subtype.ext he
  have hr : ∀ j, (R j).constantCoeff = 0 := by
    intro j
    have he := congrArg constantCoeff (hR j)
    rw [origin_subst _ hW,hW] at he
    exact Subtype.ext he
  have h₀ (j : T) : (F j).constantCoeff = 0 := by
    rw [show F j = X j - R j + linComb L A j from rfl,map_add,map_sub,
      constantCoeff_X,hr,constantCoeff_linComb L ha,sub_zero,add_zero]
  have h₁ : jac F = 1 := by
    have he : jac F = jac (X : T → MvPowerSeries T (valRingCp p)) - jac R + jac (linComb L A) := by
      ext j k
      simp only [F,jac_apply,map_add,map_sub,Matrix.add_apply,Matrix.sub_apply]
    rw [he,jac_X,jac_linComb,hL,sub_add_cancel]
  refine smooth_of_jac_eq_one hW h₀ h₁ (fun j => ?_) i
  have hw := hasSubst_of_constantCoeff_zero hW
  have hx : seriesToCp (X j : MvPowerSeries T (valRingCp p)) = X j := by simp [seriesToCp]
  unfold F
  rw [map_add,map_sub,hx,subst_add hw,subst_sub hw,subst_X hw,hR,sub_self,zero_add]
  exact smooth_linear ha hW hA L j

end

open New MvPowerSeries SmoothChart Ordinary Tate.FormalInverse

variable {I T S : Type} [Fintype T] [Fintype S] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {D : S → MvPowerSeries I ℂ_[p]} {r : I → ℂ_[p]}

/-- Integral lifts in the ambient smooth chart, with the projected
cotangent module spanned by the differentials of the chosen functions. -/
def CotangentGenerators (P : Parameters I T p) (r : I → ℂ_[p])
    (D : S → MvPowerSeries I ℂ_[p]) : Prop :=
  ∃ (R : T → MvPowerSeries T (valRingCp p)) (A : S → MvPowerSeries T (valRingCp p))
    (L : Matrix T S (valRingCp p)),
    (∀ j, (seriesToCp (R j)).subst P.u = rescale r (P.u j)) ∧
    (∀ x, (seriesToCp (A x)).subst P.u = D x) ∧ jac R = L * jac A

theorem CotangentGenerators.smooth (H : CotangentGenerators P r D) (x : S) :
    D x ∈ P.base.ring := by
  obtain ⟨_,A,_,_,hA,_⟩ := H
  exact (mem_iff P.u P.zero).mpr ⟨A x,hA x⟩

theorem CotangentGenerators.pullback (H : CotangentGenerators P r D)
    (hd : ∀ x, (D x).constantCoeff = 0) (hr : r * r = r)
    (hf : ∀ x, rescale r (D x) = D x) (j : T) :
    rescale r (P.u j) ∈ functions D hd := by
  classical
  obtain ⟨R,A,L,hR,hA,hL⟩ := H
  refine smooth_of_cotangent (W := fun i => rescale r (P.u i)) (R := R) (A := A)
    (fun i => by simp [P.zero]) (fun i => ?_) (fun x => ?_) L hL j
  · rw [← rescale_subst P.zero,hR,rescale_rescale,hr]
  rw [← rescale_subst P.zero,hA,hf]

end Colmez.Local.Good
