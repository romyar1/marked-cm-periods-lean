import ColmezArithmetic.GoodAxisFirst

/-!
# First-order comparison of addition in smooth and Lie variables
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {u : T → MvPowerSeries I ℂ_[p]} {A : T → MvPowerSeries (Triple T) ℂ_[p]}

theorem jac_addition {J S : Type} (F G : J → MvPowerSeries S ℂ_[p]) :
    jac (fun i => F i + G i) = jac F + jac G := by
  ext i j
  rw [jac_apply,map_add]
  rfl

omit [Fintype I] [Fintype T] in
theorem addition_linear :
    linear (1 : T → ℂ_[p]) 1 0 = fun i => block (R := ℂ_[p]) 0 i + block 1 i := by
  funext i
  simp [linear,block]

theorem addition_jacobian (hu : ∀ t, (u t).constantCoeff = 0)
    (ha : ∀ t, (A t).constantCoeff = 0) (hj : jac A = jac (linear (1 : T → ℂ_[p]) 1 0)) :
    jac (fun t => (A t).subst (triple u)) = jac (fun t => pull 1 1 0 (u t)) := by
  have he (t : T) : (linear (1 : T → ℂ_[p]) 1 0 t).subst (triple u) =
      (u t).subst (block 0) + (u t).subst (block 1) := by
    have hs := hasSubst_of_constantCoeff_zero (triple_zero hu)
    rw [addition_linear,subst_add hs]
    simp only [block,subst_X hs]
    rfl
  have hb (k : Fin 3) (i : I) : constantCoeff (block (R := ℂ_[p]) k i) = 0 := by
    simp [block]
  have h : jac (fun t => (A t).subst (triple u)) =
      jac (fun t => (linear (1 : T → ℂ_[p]) 1 0 t).subst (triple u)) := by
    rw [jac_subst ha (triple_zero hu),jac_subst (linear_zero _ _ _) (triple_zero hu),hj]
  rw [h]
  simp only [he,pull,substAlgHom_apply]
  rw [jac_addition,jac_subst hu (hb 0),jac_subst hu (hb 1),jac_subst hu (linear_zero _ _ _),
    addition_linear,jac_addition,Matrix.mul_add]

end Colmez.Local.Good
