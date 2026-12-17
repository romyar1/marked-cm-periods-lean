import ColmezArithmetic.SeparationVacuumScheme

/-!
# Nonvanishing on the generic fibre of an arc

A theta coordinate is nonzero at each complex point. The Picard
identity of the fibre map gives a section of the pulled-back
algebraic bundle which stays nonzero at the chosen point.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {N : ℕ} {D : PowerBase N} {E : Type} [Field E] [CMType E]
  {X : PullbackModel E N D.Sections D.J}
  (i : D.FibreMap X) (z : TorusSpace E)

abbrev FibreMap.projection : X.A.left ⟶ D.A.left := i.π.left

theorem FibreMap.nonzero_pull (t : Spec (of ℂ) ⟶ X.A.left) :
    ∃ (j : D.I) (q : (D.L.pull i.projection).H0 X.O),
      LandsIn t ((D.L.pull i.projection).opens j) ∧ q.val j (of ℂ) t ≠ 0 := by
  obtain ⟨j,hj⟩ := (D.L.pull i.projection).exists_landsIn t
  obtain ⟨a,ha⟩ := X.L.exists_landsIn t
  have he : (D.L.pull i.projection).picClass = X.L.picClass.pull (𝟙 X.A.left) := by
    rw [Pic.pull_id,i.sections.picClass_eq]
    rfl
  obtain ⟨T,u,hu,hT⟩ := exists_lift_between (Y := X.A) X.L (D.L.pull i.projection) (𝟙 _) he
  let p : X.L.H0 X.O := coordSection X.coords.isLinearSystem a
  refine ⟨j,T p,hj,?_⟩
  have h : LandsIn t (((D.L.pull i.projection).mul (X.L.pull (𝟙 _)).inv).opens (j,a)) := by
    simp [ha]
    exact hj
  rw [hT p j a (of ℂ) t hj (by simpa using ha),Category.comp_id]
  have hp : p.val a (of ℂ) t = 1 := X.L.transition_self a _ _ ha
  rw [hp,mul_one]
  exact (hu.2 (j,a) (of ℂ) t h).ne_zero

theorem FibreMap.reading_of_nonzero {j : D.I}
    (hj : LandsIn (atGeneric X.u.expMap z ≫ i.projection) (D.L.opens j))
    (p : D.Sections) (hp : p.val j (of ℂ) (atGeneric X.u.expMap z ≫ i.projection) ≠ 0) :
    X.read p z ≠ 0 := by
  let t := atGeneric X.u.expMap z
  obtain ⟨a,ha⟩ := (X.coords.hasFieldCoords z).exists_ne_zero
  have hax : LandsIn t (X.L.opens a) :=
    (X.coords.hasFieldCoords z a).1.mpr (isUnit_iff_ne_zero.mpr ha)
  obtain ⟨u,hu,hpull⟩ := i.sections
  have ht : LandsIn t ((X.L.mul (D.L.pull i.projection).inv).opens (a,j)) := by
    change LandsIn (t ≫ i.projection) (D.L.opens j) at hj
    simp [hax,hj]
  have hn := mul_ne_zero (hu.2 (a,j) (of ℂ) t ht).ne_zero hp
  intro hr
  have he := (thetaEval_eq_iff X.coords (X.sectionOf p) (X.read p)).mp rfl a z ha
  rw [hr,zero_div] at he
  exact hn ((hpull p a j (of ℂ) t hax hj).symm.trans he)

end PowerBase
end Colmez.Vacuum
