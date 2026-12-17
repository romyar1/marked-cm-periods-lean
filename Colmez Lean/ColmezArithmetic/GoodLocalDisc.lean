import ColmezArithmetic.GoodReadingPair
import ColmezArithmetic.GoodReadingCenter
import Lib.Shimura.AbelianScheme.Pairings

/-!
# Scalar extension of the original formal point over the valuation ring
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint
open scoped MonoidalCategory

variable {B : CommRingCat} {A : Over (Spec B)} [AddObj A]
    {R T : Type} [CommRing R] {b : B ⟶ of R}

abbrev extended (A : Over (Spec B)) (b : B ⟶ of R) := (Over.pullback (Spec.map b)).obj A

abbrev projection (A : Over (Spec B)) (b : B ⟶ of R) :
    (Over.map (Spec.map b)).obj (extended A b) ⟶ A :=
  (Over.mapPullbackAdj (Spec.map b)).counit.app A

abbrev baseChange (A : Over (Spec B)) [AddObj A] (b : B ⟶ of R) :=
  isGroupBaseChange_counit (O := ℤ) (A := A) (Spec.map b)

def discBase (b : B ⟶ of R) (T : Type) : disc b T ⟶ Over.mk (Spec.map b) :=
  Over.homMk (specMap C) (Spec.map_comp b (ofHom C)).symm

def extendDisc (q : disc b T ⟶ A) : disc (𝟙 (of R)) T ⟶ extended A b :=
  (baseChange A b).pointEquiv.symm (Over.homMk q.left (by
    rw [Over.w]
    change Spec.map (b ≫ ofHom C) = Spec.map (𝟙 _ ≫ ofHom C) ≫ Spec.map b
    rw [Category.id_comp,Spec.map_comp]))

theorem extendDisc_fst (q : disc b T ⟶ A) :
    (extendDisc q).left ≫ (projection A b).left = q.left := by
  unfold extendDisc
  exact congrArg CommaMorphism.left ((baseChange A b).pointEquiv.apply_symm_apply _)

theorem extendDisc_eq (q : disc b T ⟶ A) :
    (extendDisc q).left = (lift q (discBase b T)).left := by
  apply (baseChange A b).isPullback.hom_ext
  · exact (extendDisc_fst q).trans (congrArg CommaMorphism.left (lift_fst q (discBase b T))).symm
  · rw [Over.w]
    have h := congrArg CommaMorphism.left (lift_snd q (discBase b T))
    change Spec.map (𝟙 _ ≫ ofHom (C (σ := T) (R := R))) = _
    rw [Category.id_comp]
    exact h.symm

theorem extendDisc_based {q : disc b T ⟶ A} (hq : Based q) : Based (extendDisc q) := by
  apply (baseChange A b).pointEquiv.injective
  rw [map_zero]
  have h₀ : origin b T ≫ q = 0 := hq
  apply Over.OverMorphism.ext
  change (specMap constantCoeff ≫ (extendDisc q).left) ≫ (projection A b).left = _
  rw [Category.assoc,extendDisc_fst]
  change (origin b T ≫ q).left = _
  rw [h₀]
  let r : (Over.map (Spec.map b)).obj (Over.mk (Spec.map (𝟙 (of R)))) ⟶ Over.mk (Spec.map b) :=
    Over.homMk (𝟙 _) (by simp)
  have hr := congrArg CommaMorphism.left (show r ≫ (0 : Over.mk (Spec.map b) ⟶ A) = 0 from AddMonObj.comp_zero r)
  change 𝟙 _ ≫ _ = _ at hr
  rwa [Category.id_comp] at hr


end Colmez.Local.FrameReading
