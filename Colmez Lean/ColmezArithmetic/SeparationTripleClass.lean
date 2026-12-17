import ColmezArithmetic.SeparationTripleLines

/-!
# Vanishing of the cubical comparison on the double cover

The parallelogram identity gives additivity of twice the pairing.
After pullback by doubling every term scales by four with the same
correction from the constant line. The Rosati identity already
holds before the pullback.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Colmez.Vacuum.Refinement
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {I : Type} (L : LineBundle A.left I)
    {T : Over S} {c : Pic A.left} (x y z : T ⟶ A)

def cubeGap (c : Pic A.left) (x y z : T ⟶ A) :=
  c.atPoint (x+y) + c.atPoint (x+z) + c.atPoint (y+z) + c.atPoint (0 : T ⟶ A) -
    (c.atPoint (x+y+z) + c.atPoint x + c.atPoint y + c.atPoint z)

theorem cube_twice (hc : c.ParallelogramLaw) : 2 • cubeGap c x y z = 0 := by
  have h := twice_add z hc x y
  unfold cubeGap
  unfold Pic.pairing at h
  linear_combination (norm := module) -h

set_option maxHeartbeats 950000 in
theorem cube_double (hc : c.ParallelogramLaw) :
    cubeGap c (x+x) (y+y) (z+z) = 0 := by
  have hd (v : T ⟶ A) := hc v v
  have hx := hd x
  have hy := hd y
  have hz := hd z
  have hxy := hd (x+y)
  have hxz := hd (x+z)
  have hyz := hd (y+z)
  have hxyz := hd (x+y+z)
  have h := cube_twice x y z hc
  simp only [sub_self] at hx hy hz hxy hxz hyz hxyz
  unfold cubeGap at h ⊢
  rw [add_add_add_comm x x y y,add_add_add_comm x x z z,add_add_add_comm y y z z,
    add_add_add_comm (x+y) (x+y) z z]
  linear_combination (norm := module) 2 • h + hxy + hxz + hyz - hxyz - hx - hy - hz

theorem cube_class : (cubeLine L).picClass =
    cubeGap L.picClass (first A) (second A) (third A) := rfl

theorem cube_at (q : T ⟶ Triple A) :
    (cubeLine L).picClass.pull q.left =
      cubeGap L.picClass (q ≫ first A) (q ≫ second A) (q ≫ third A) := by
  rw [cube_class]
  simp only [cubeGap,Pic.atPoint,map_add,map_sub,← Pic.pull_comp,← Over.comp_left,comp_add,comp_zero]

theorem cube_origin : (cubeLine L).picClass.pull (0 : 𝟙_ (Over S) ⟶ Triple A).left = 0 := by
  rw [cube_at]
  simp only [first,second,third,AddMonObj.zero_comp,cubeGap,add_zero,sub_self]

theorem cube_pull (hc : L.picClass.ParallelogramLaw) :
    (cubeLine L).picClass.pull ((2 : ℕ) • 𝟙 (Triple A)).left = 0 := by
  rw [cube_at,two_smul]
  simp only [first,second,third,add_comp,Category.id_comp]
  exact cube_double _ _ _ hc

variable {O : Type} [Ring O] [ModuleObj O A] (a b : O)

theorem rosati_class
    (hr : L.picClass.pairing (a • first A) (second A) =
      L.picClass.pairing (first A) (b • second A)) : (rosatiLine L a b).picClass = 0 := by
  let x := first A
  let y := second A
  let c := L.picClass
  change c.atPoint (x + b•y) + c.atPoint (a•x) + c.atPoint y -
    (c.atPoint (a•x + y) + c.atPoint x + c.atPoint (b•y)) = 0
  change c.pairing (a•x) y = c.pairing x (b•y) at hr
  unfold Pic.pairing at hr
  linear_combination (norm := module) -hr

end Colmez.Vacuum.Refinement
