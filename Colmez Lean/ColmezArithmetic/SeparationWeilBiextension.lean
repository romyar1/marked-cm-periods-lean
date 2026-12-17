import ColmezArithmetic.SeparationWeilCube
import ColmezArithmetic.SeparationWeilPoincare

/-!
# Construct the symmetric biextension from an ordinary line

Pull back the ordinary line along addition, subtract both projections,
and restore the constant at zero. The cube gives biadditivity over the
integer base. Only the parallelogram and adjoint laws of the original
class need to be checked at the marked complex fibre.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.Poincare
open Refinement IntegralSection
section
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {I : Type} (M : LineBundle A.left I)
    {T : Over S} (x y z : T ⟶ A)

def associated :=
  let f (g : A ⊗ A ⟶ A) := M.pull g.left
  ((f (fst A A + snd A A)).mul (f 0)).mul ((f (fst A A)).mul (f (snd A A))).inv

theorem associated_class :
    (associated M).picClass = M.picClass.atPoint (fst A A + snd A A) +
      M.picClass.atPoint (0 : A ⊗ A ⟶ A) -
      (M.picClass.atPoint (fst A A) + M.picClass.atPoint (snd A A)) := rfl

theorem associated_value : value (associated M) x y = M.picClass.pairing x y := by
  rw [value,associated_class]
  simp only [Pic.atPoint,Pic.pairing,map_add,map_sub,← Pic.pull_comp,← Over.comp_left,
    comp_add,comp_zero,lift_fst,lift_snd]
  abel

theorem pair_add_of_cube (h : (cubeLine M).picClass = 0) :
    M.picClass.pairing (x+y) z = M.picClass.pairing x z + M.picClass.pairing y z := by
  have he := cube_at M (lift x (lift y z))
  simp only [h,map_zero,first,second,third,← Category.assoc,lift_fst,lift_snd] at he
  unfold cubeGap at he
  unfold Pic.pairing
  linear_combination (norm := module) he

end
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E) {I : Type} (M : LineBundle B.A.left I) [ModuleObj (𝓞 E) B.A]

def PolarizedClass (B : HodgeChart L n) (σ : L →+* ℂ) (E : Type) [Field E] [CMType E]
    [ModuleObj (𝓞 E) B.A] (c : Pic B.A.left) : Prop :=
  let D := Change.fibreClass (complexMap σ) c
  D.ParallelogramLaw ∧
    ∀ (a : 𝓞 E) ⦃T : Over (Spec (of ℂ))⦄ (x y : T ⟶ Change.fibre (A := B.A) (complexMap σ)),
      D.pairing (a • x) y = D.pairing x (star a • y)

set_option maxHeartbeats 1500000 in
theorem associated_polarization (hc : C.Covers) (hp : PolarizedClass B σ E M.picClass) :
    Polarization (associated M) (𝓞 E) := by
  have hpar := Change.symmetric_of_fibre (complexMap σ) (complexMap_injective σ)
    (A := B.A) (c := M.picClass) hp.1
  refine ⟨?_,?_,?_⟩
  · intro T x y
    rw [associated_value,associated_value,pairing_comm]
  · intro T x y z
    rw [associated_value,associated_value,associated_value]
    exact pair_add_of_cube M x y z (C.cube_of_parallelogram M hc hpar)
  · intro a T x y
    rw [associated_value,associated_value]
    exact Change.adjoint_of_fibre (complexMap σ) (complexMap_injective σ) a (star a)
      (hp.2 a) x y

end Colmez.Vacuum.Poincare
