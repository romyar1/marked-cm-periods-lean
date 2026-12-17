import ColmezArithmetic.GoodAxisFirst

/-!
# Integral invariant vector fields from smooth addition and the tangent coefficients
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {u : T → MvPowerSeries I ℂ_[p]} {hu : ∀ i, (u i).constantCoeff = 0}

theorem translate_first_third {v : MvPowerSeries I ℂ_[p]}
    (h : pull 1 1 0 v ∈ functions (triple u) (triple_zero hu)) :
    pull 1 0 1 v ∈ functions (triple u) (triple_zero hu) := by
  let f : Fin 3 → Fin 3 := fun i => if i = 1 then 2 else i
  let w : Triple I → MvPowerSeries (Triple I) ℂ_[p] := fun i => block (f i.1) i.2
  have hw : ∀ i, (w i).constantCoeff = 0 := by simp [w,block]
  have hs := hasSubst_of_constantCoeff_zero hw
  have ht (i : Triple T) : (triple u i).subst w ∈ functions (triple u) (triple_zero hu) := by
    rw [triple,subst_comp_subst_apply (block_subst _) hs]
    have he (j : I) : (block (R := ℂ_[p]) i.1 j).subst w = block (f i.1) j :=
      subst_X hs _
    simp only [he]
    exact copy hu _ (coordinate_mem hu _)
  have ha := smooth_substitution hw ht (ha := triple_zero hu) h
  have he : (pull 1 1 0 v).subst w = pull 1 0 1 v := by
    rw [pull,pull,substAlgHom_apply,substAlgHom_apply,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (linear_zero _ _ _)) hs]
    congr 1
    funext i
    simp only [linear,subst_add hs,subst_mul hs,subst_X hs,subst_C]
    simp [w,block,f]
  rwa [he] at ha

/-- Invariant derivatives are obtained by differentiating the addition
law in a variable that is then set equal to zero. This needs integrality
of the tangent matrix, with no integrality condition on its inverse. -/
theorem invariant_of_addition (hJ : ∀ t i, ‖jac u t i‖ ≤ 1)
    (ha : ∀ t, pull 1 1 0 (u t) ∈ functions (triple u) (triple_zero hu))
    (t : T) (i : I) : pderiv i (u t) ∈ functions u hu :=
  invariant_of_translated (hu := hu) hJ (fun j => translate_first_third (hu := hu) (ha j)) t i

end Colmez.Local.Good
