import ColmezArithmetic.SeparationRefineReading

/-!
# Integral comparison lines on the triple product

We keep the constant pullback in the last factor of the cube. Thus the
expressions on the two sides have equal degree even in a local frame
whose value at the origin is not one.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Colmez.Vacuum.Refinement
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {I : Type}
    (L : LineBundle A.left I) {O : Type} [Ring O] [ModuleObj O A] (a b : O)

abbrev Triple (A : Over S) := A ⊗ (A ⊗ A)
abbrev first (A : Over S) : Triple A ⟶ A := fst A (A ⊗ A)
abbrev second (A : Over S) : Triple A ⟶ A := snd A (A ⊗ A) ≫ fst A A
abbrev third (A : Over S) : Triple A ⟶ A := snd A (A ⊗ A) ≫ snd A A

abbrev four {X : Scheme.{0}} (P Q R T : LineBundle X I) :=
  ((P.mul Q).mul R).mul T

abbrev three {X : Scheme.{0}} (P Q R : LineBundle X I) :=
  (P.mul Q).mul R

abbrev cubeIndex (i : I) := ((((i,i),i),i),(((i,i),i),i))
abbrev rosatiIndex (i : I) := (((i,i),i),((i,i),i))

def cubeLine :=
  let x := first A
  let y := second A
  let z := third A
  let f (r : Triple A ⟶ A) := L.pull r.left
  (four (f (x+y)) (f (x+z)) (f (y+z)) (f 0)).mul
    (four (f (x+y+z)) (f x) (f y) (f z)).inv

def rosatiLine :=
  let x := first A
  let y := second A
  let f (r : Triple A ⟶ A) := L.pull r.left
  (three (f (x+b•y)) (f (a•x)) (f y)).mul
    (three (f (a•x+y)) (f x) (f (b•y))).inv

variable {T : Over S} {i : I}

private theorem zero_in {X : Over S} [AddObj X] (f : X ⟶ A)
    (hf : (0 : T ⟶ X) ≫ f = 0) (hi : LandsIn (0 : T ⟶ A).left (L.opens i)) :
    LandsIn (0 : T ⟶ X).left ((L.pull f.left).opens i) := by
  apply landsIn_preimage.mpr
  rw [← Over.comp_left,hf]
  exact hi

theorem ratio_zero (hi : LandsIn (0 : T ⟶ A).left (L.opens i)) :
    LandsIn (0 : T ⟶ A).left ((ratio L a).opens (ratioIndex i)) := by
  refine landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨zero_in _ _ ?_ hi,
    landsIn_inf.mpr ⟨zero_in _ _ ?_ hi,zero_in _ _ ?_ hi⟩⟩,
    landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hi,hi⟩,zero_in _ _ ?_ hi⟩⟩
  all_goals simp only [comp_add,comp_zero,ModuleObj.comp_smul,Category.comp_id,smul_zero,add_zero]

theorem cube_zero (hi : LandsIn (0 : T ⟶ A).left (L.opens i)) :
    LandsIn (0 : T ⟶ Triple A).left ((cubeLine L).opens (cubeIndex i)) := by
  refine landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr
    ⟨zero_in _ _ ?_ hi,zero_in _ _ ?_ hi⟩,zero_in _ _ ?_ hi⟩,zero_in _ _ ?_ hi⟩,
    landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr
    ⟨zero_in _ _ ?_ hi,zero_in _ _ ?_ hi⟩,zero_in _ _ ?_ hi⟩,zero_in _ _ ?_ hi⟩⟩
  all_goals simp only [first,second,third,comp_add,comp_zero,AddMonObj.zero_comp,add_zero]

theorem rosati_zero (hi : LandsIn (0 : T ⟶ A).left (L.opens i)) :
    LandsIn (0 : T ⟶ Triple A).left ((rosatiLine L a b).opens (rosatiIndex i)) := by
  refine landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr
    ⟨zero_in _ _ ?_ hi,zero_in _ _ ?_ hi⟩,zero_in _ _ ?_ hi⟩,
    landsIn_inf.mpr ⟨landsIn_inf.mpr
    ⟨zero_in _ _ ?_ hi,zero_in _ _ ?_ hi⟩,zero_in _ _ ?_ hi⟩⟩
  all_goals simp only [first,second,comp_add,AddMonObj.zero_comp,add_zero]

end Colmez.Vacuum.Refinement
