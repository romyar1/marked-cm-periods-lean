import ColmezArithmetic.GoodLocalExtend
import ColmezArithmetic.GoodLocalProjection
import ColmezArithmetic.SeparationModelPairing

/-!
# Period, holomorphicity and CM action on the integral extension
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint
open MonoidalCategory ValuativeArc

variable {B : CommRingCat} {A : Over (Spec B)} [AddObj A]
    {R : Type} [CommRing R] [ValuativeArc R] {b : B ⟶ of R}

variable {V : Type} [FinComplexSpace V] {s : Spec (of ℂ) ⟶ Spec B}
    (hs : genericPt (O := R) ≫ Spec.map b = s)
    (e : V →+ (Over.mk s ⟶ A))

variable (u : V →+ (𝟙_ (Over (Spec (of R))) ⟶ extended A b))
    (h : ∀ z, atGeneric u z ≫ (projection A b).left = (e z).left)

theorem atGeneric_base (z : V) :
    atGeneric u z ≫ (extended A b).hom = genericPt := by
  exact Over.w (toUnit (Over.mk genericPt) ≫ u z)

include h in
theorem integral_hol (h₀ : ∀ z, HolomorphicAt (fun w => (e w).left) z) (z : V) :
    HolomorphicAt (atGeneric u) z := by
  apply holomorphic_extension _ (atGeneric_base u)
  simp only [h]
  exact h₀ z

include h in
theorem integral_period [IsProper (extended A b).hom] {z : V} (hz : e z = 0) : u z = 0 := by
  rw [← map_zero u]
  apply (bijective_restrict_genericPt (A := extended A b)).injective
  apply Over.OverMorphism.ext
  apply (baseChange A b).isPullback.hom_ext
  · change atGeneric u z ≫ (projection A b).left = atGeneric u 0 ≫ (projection A b).left
    rw [h,h,hz,map_zero]
  · exact (atGeneric_base u z).trans (atGeneric_base u 0).symm

variable {D : Type} [CommRing D] [ModuleObj D A]

include h in
theorem integral_action (a : D) (Q : V → V) (hQ : ∀ z, a • e z = e (Q z)) (z : V) :
    atGeneric u z ≫ (a • 𝟙 (extended A b)).left = atGeneric u (Q z) := by
  let cm := isGroupBaseChange_counit (O := D) (A := A) (Spec.map b)
  apply cm.isPullback.hom_ext
  · rw [Category.assoc,cm.smul_id_comp,← Category.assoc,h,← Over.comp_left,
      ModuleObj.comp_smul,Category.comp_id,hQ,h]
  · rw [Category.assoc,Over.w,atGeneric_base,atGeneric_base]

omit [ValuativeArc R] in
theorem integral_adjoint {I : Type} (L : LineBundle A.left I) (b : B ⟶ of R) (a d : D)
    (hr : ∀ ⦃U : Over (Spec B)⦄ (x y : U ⟶ A),
      L.picClass.pairing (a • x) y = L.picClass.pairing x (d • y))
    (x y : extended A b ⟶ extended A b) :
    (show Pic (extended A b).left from (L.pull (projection A b).left).picClass).pairing (a • x) y =
      (show Pic (extended A b).left from (L.pull (projection A b).left).picClass).pairing x (d • y) :=
  Change.adjoint (isGroupBaseChange_counit (O := D) (A := A) (Spec.map b)) a d hr x y


end Colmez.Local.FrameReading
