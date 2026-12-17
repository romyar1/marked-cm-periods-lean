import ColmezArithmetic.SeparationSignTate
import ColmezArithmetic.SeparationTripleClass

/-!
# The diagonal of the polarized Poincaré bundle

The trace-one pullback of a symmetric biextension recovers the given
pairing. Its class satisfies the parallelogram and trace-one identities
integrally, without an ambiguity by a line of order two.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.Poincare
open Refinement
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {I : Type}
    (P : LineBundle (A ⊗ A).left I) {T : Over S} (x y z : T ⟶ A)
    {O : Type} [Ring O] [Star O] [ModuleObj O A]

def value := P.picClass.pull (lift x y).left

structure Polarization (O : Type) [Ring O] [Star O] [ModuleObj O A] : Prop where
  symmetric : ∀ ⦃T : Over S⦄ (x y : T ⟶ A), value P x y = value P y x
  add : ∀ ⦃T : Over S⦄ (x y z : T ⟶ A), value P (x+y) z = value P x z + value P y z
  adjoint : ∀ a : O, ∀ ⦃T : Over S⦄ (x y : T ⟶ A), value P (a • x) y = value P x (star a • y)

def diagonalLine (a : O) := P.pull (lift (𝟙 A) (a • 𝟙 A)).left

variable (a : O)

omit [Star O] in
theorem diagonal_at : (diagonalLine P a).picClass.atPoint x = value P x (a • x) := by
  rw [Pic.atPoint,diagonalLine,← Pic.pull_picClass,← Pic.pull_comp,← Over.comp_left,
    comp_lift,ModuleObj.comp_smul,Category.comp_id]
  rfl

variable {P} (h : Polarization P O)
include h

theorem Polarization.add_right : value P x (y+z) = value P x y + value P x z := by
  rw [h.symmetric,h.add,h.symmetric y,h.symmetric z]

theorem Polarization.zero : value P 0 x = 0 := by
  have e := h.add 0 0 x
  rw [zero_add] at e
  exact (left_eq_add.mp e)

theorem Polarization.sub : value P (x-y) z = value P x z - value P y z := by
  rw [eq_sub_iff_add_eq,← h.add,sub_add_cancel]

theorem Polarization.sub_right : value P x (y-z) = value P x y - value P x z := by
  rw [h.symmetric,h.sub,h.symmetric y,h.symmetric z]

theorem Polarization.parallelogram : (diagonalLine P a).picClass.ParallelogramLaw := by
  intro U v w
  simp only [diagonal_at,smul_add,smul_sub,h.add,h.sub,h.add_right,h.sub_right,h.zero]
  abel

theorem Polarization.pairing (ha : a + star a = 1) :
    (diagonalLine P a).picClass.pairing x y = value P x y := by
  have he : value P y (a • x) = value P x (star a • y) := (h.symmetric _ _).trans (h.adjoint _ _ _)
  have hs := h.add_right x (a • y) (star a • y)
  rw [← add_smul,ha,one_smul] at hs
  simp only [Pic.pairing,diagonal_at,smul_add,h.add,h.add_right,h.zero,he]
  linear_combination (norm := module) -hs

theorem Polarization.graph (ha : a + star a = 1) :
    (ratio (diagonalLine P a) a).picClass = 0 := by
  have he := h.pairing (𝟙 A) (a • 𝟙 A) a ha
  rw [← diagonal_at] at he
  have hz : (diagonalLine P a).picClass.atPoint (0 : A ⟶ A) = 0 := by
    rw [diagonal_at,h.zero]
  rw [ratio_class,gap,hz]
  unfold Pic.pairing at he
  rw [hz] at he
  linear_combination (norm := module) he

end Colmez.Vacuum.Poincare
