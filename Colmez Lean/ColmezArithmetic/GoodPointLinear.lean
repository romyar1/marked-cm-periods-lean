import ColmezArithmetic.GoodIntegralLaw

/-!
# Reading the differential of an addition law by restriction to each argument
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open Good Ordinary SmoothChart Tate.FormalInverse

variable {R T U : Type} [CommRing R] [Fintype T]

def axis (k : Fin 3) (j : Triple T) : MvPowerSeries T R :=
  if j.1 = k then X j.2 else 0

omit [Fintype T] in
theorem axis_zero (k : Fin 3) (j : Triple T) : constantCoeff (axis (R := R) k j) = 0 := by
  unfold axis
  split <;> simp

theorem axis_jac (k : Fin 3) (F : U → MvPowerSeries (Triple T) R)
    (hf : ∀ t, (F t).constantCoeff = 0) (t : U) (i : T) :
    jac (fun j => (F j).subst (axis (R := R) k)) t i = jac F t (k,i) := by
  rw [jac_subst hf (axis_zero k),Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp [axis,jac_apply,coeff_X,Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  · intro l _ hl
    simp [axis,jac_apply,hl]
  simp

theorem jac_of_axes {F G : U → MvPowerSeries (Triple T) R}
    (hf : ∀ t, (F t).constantCoeff = 0) (hg : ∀ t, (G t).constantCoeff = 0)
    (he : ∀ k : Fin 3, ∀ j, (F j).subst (axis (R := R) k) = (G j).subst (axis (R := R) k)) :
    jac F = jac G := by
  ext t ⟨k,i⟩
  rw [← axis_jac k F hf,← axis_jac k G hg,funext (he k)]

def pair (j : Triple T) : MvPowerSeries T R :=
  if j.1 = 2 then 0 else X j.2

omit [Fintype T] in
theorem pair_zero (j : Triple T) : constantCoeff (pair (R := R) j) = 0 := by
  unfold pair
  split <;> simp

theorem jac_double [DecidableEq T] {A : T → MvPowerSeries (Triple T) R}
    (ha : ∀ t, (A t).constantCoeff = 0)
    (h : jac A = jac (fun i => block (R := R) 0 i + block 1 i)) (t j : T) :
    coeff (Finsupp.single j 1) ((A t).subst (pair (R := R))) = if j = t then 2 else 0 := by
  let G : T → MvPowerSeries (Triple T) R := fun i => block 0 i + block 1 i
  have hg (i) : (G i).constantCoeff = 0 := by simp [G,block]
  have he : jac (fun i => (A i).subst (pair (R := R))) = jac (fun i => (G i).subst (pair (R := R))) := by
    rw [jac_subst ha pair_zero,jac_subst hg pair_zero,h]
  change jac (fun i => (A i).subst (pair (R := R))) t j = _
  rw [he,jac_apply]
  have hs := hasSubst_of_constantCoeff_zero (pair_zero (R := R) (T := T))
  simp only [G,block,subst_add hs,subst_X hs]
  simp [pair,coeff_X,Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0),eq_comm]
  split <;> simp [one_add_one_eq_two]

end Colmez.Local.SeriesPoint
