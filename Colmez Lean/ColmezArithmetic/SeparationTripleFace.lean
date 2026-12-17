import ColmezArithmetic.SeparationTriplePoints
import ColmezArithmetic.SeparationTripleFactor

/-!
# Faces of the cubical comparison and their multipliers

Each face is a morphism on the product together with its linear action
on the covering space. The period condition is included in the map.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E)

structure Face where
  g : Triple B.A ⟶ B.A
  m : (Fin 3 → TorusSpace E) →L[ℂ] TorusSpace E
  lift : ∀ z, tripleMap C.e z ≫ g = C.e (m z)
  periods : ∀ l ∈ triplePeriods (realLattice E Unit), m l ∈ realLattice E Unit

namespace Face

def x : C.Face := ⟨first B.A,.proj 0,triple_first C.e,fun _ hl => hl 0⟩
def y : C.Face := ⟨second B.A,.proj 1,triple_second C.e,fun _ hl => hl 1⟩
def z : C.Face := ⟨third B.A,.proj 2,triple_third C.e,fun _ hl => hl 2⟩
def nil : C.Face := ⟨0,0,fun w => by rw [comp_zero,_root_.zero_apply,map_zero],
  fun _ _ => zero_mem _⟩

variable {C} (u v : C.Face)

def plus : C.Face where
  g := u.g + v.g
  m := u.m + v.m
  lift w := by rw [comp_add,u.lift,v.lift,_root_.add_apply,map_add]
  periods _ hl := add_mem (u.periods _ hl) (v.periods _ hl)

def scale [ModuleObj (𝓞 E) B.A] (act : C.Equivariant) (a : 𝓞 E) : C.Face where
  g := a • u.g
  m := (diagonal a).comp u.m
  lift w := by rw [ModuleObj.comp_smul,u.lift,ContinuousLinearMap.comp_apply,act]
  periods _ hl := diagonal_lattice a (u.periods _ hl)

variable (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)

def frame : AnalyticFrame (fun z => (tripleMap C.e z).left) (H.bundle.pull u.g.left) :=
  F.face _ u.m (fun z => congrArg Over.Hom.left (u.lift z))

theorem transforms (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E)) :
    (u.frame F).Transforms (triplePeriods (realLattice E Unit)) (fun l z => factor (u.m l) (u.m z)) :=
  F.transforms_face (a := factor) _ u.m (fun z => congrArg Over.Hom.left (u.lift z)) u.periods aut

theorem constant : ((nil C).frame F).Transforms (triplePeriods (realLattice E Unit))
    (fun _ _ => 1) := by
  intro l _ z i _
  exact (one_mul _).symm

end Face

set_option maxHeartbeats 1400000 in
theorem cube_frame (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E)) :
    ∃ G : AnalyticFrame (fun z => (tripleMap C.e z).left) (cubeLine H.bundle),
      G.Transforms (triplePeriods (realLattice E Unit)) (fun _ _ => 1) ∧
      ∀ (w : Fin 3 → TorusSpace E) (i : H.I), G.value w (cubeIndex i) =
        (F.value (w 0+w 1) i * F.value (w 0+w 2) i * F.value (w 1+w 2) i * F.value 0 i) *
        (F.value (w 0+w 1+w 2) i * F.value (w 0) i * F.value (w 1) i * F.value (w 2) i)⁻¹ := by
  let x := Face.x C
  let y := Face.y C
  let z := Face.z C
  have m (w : C.Face) := w.transforms F aut
  have u := (((m (x.plus y)).mul (m (x.plus z))).mul (m (y.plus z))).mul (Face.constant F)
  have v := (((m ((x.plus y).plus z)).mul (m x)).mul (m y)).mul (m z)
  refine ⟨_,u.quotient v ?_ ?_,fun _ _ => rfl⟩
  · intro l hl w
    rw [mul_one]
    exact factor_cube _ _ _ (hl 0) (hl 1) (hl 2)
  · intro l hl w
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (factor_ne (add_mem (add_mem (hl 0) (hl 1)) (hl 2)) _)
      (factor_ne (hl 0) _)) (factor_ne (hl 1) _)) (factor_ne (hl 2) _)

set_option maxHeartbeats 1400000 in
theorem rosati_frame [ModuleObj (𝓞 E) B.A] (act : C.Equivariant)
    (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E)) (a : 𝓞 E) :
    ∃ G : AnalyticFrame (fun z => (tripleMap C.e z).left) (rosatiLine H.bundle a (star a)),
      G.Transforms (triplePeriods (realLattice E Unit)) (fun _ _ => 1) ∧
      ∀ (w : Fin 3 → TorusSpace E) (i : H.I), G.value w (rosatiIndex i) =
        (F.value (w 0 + diagonal (star a) (w 1)) i * F.value (diagonal a (w 0)) i * F.value (w 1) i) *
        (F.value (diagonal a (w 0) + w 1) i * F.value (w 0) i * F.value (diagonal (star a) (w 1)) i)⁻¹ := by
  let x := Face.x C
  let y := Face.y C
  let ax := x.scale act a
  let by' := y.scale act (star a)
  have m (w : C.Face) := w.transforms F aut
  have u := ((m (x.plus by')).mul (m ax)).mul (m y)
  have v := ((m (ax.plus y)).mul (m x)).mul (m by')
  refine ⟨_,u.quotient v ?_ ?_,fun _ _ => rfl⟩
  · intro l hl w
    exact factor_rosati _ _ a (hl 0) (hl 1)
  · intro l hl w
    exact mul_ne_zero (mul_ne_zero (factor_ne ((ax.plus y).periods l hl) _)
      (factor_ne (hl 0) _)) (factor_ne (by'.periods _ hl) _)

end Colmez.Vacuum.IntegralSection.Chart
