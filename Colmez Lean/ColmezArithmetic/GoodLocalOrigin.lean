import ColmezArithmetic.GoodLocalDisc

/-!
# Integral chart at the origin of an extended pullback
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint
open scoped MonoidalCategory

variable {B : CommRingCat} {A : Over (Spec B)} [AddObj A]
    {R T : Type} [CommRing R] {b : B ⟶ of R}

variable {D I : Type} [CommRing D] [ModuleObj D A] (L : LineBundle A.left I) (β : D)

theorem pull_open {i : I} (hi : LandsIn (0 : Over.mk (Spec.map b) ⟶ A).left (L.opens i)) :
    LandsIn (0 : Over.mk (Spec.map (𝟙 (of R))) ⟶ extended A b).left
      (((L.pull (projection A b).left).pull (β • 𝟙 (extended A b)).left).opens i) := by
  refine landsIn_preimage.mpr (landsIn_preimage.mpr ?_)
  rw [← Over.comp_left,ModuleObj.comp_smul,Category.comp_id,smul_zero]
  let T := Over.mk (Spec.map (𝟙 (of R)))
  let r : (Over.map (Spec.map b)).obj T ⟶ Over.mk (Spec.map b) :=
    Over.homMk (𝟙 _) (by simp [T])
  let g := isGroupBaseChange_counit (O := D) (A := A) (Spec.map b)
  have h : g.pointEquiv (0 : T ⟶ extended A b) = r ≫ (0 : Over.mk (Spec.map b) ⟶ A) := by
    rw [map_zero,AddMonObj.comp_zero]
  have h' := congrArg CommaMorphism.left h
  change (0 : T ⟶ extended A b).left ≫ (projection A b).left =
    𝟙 _ ≫ (0 : Over.mk (Spec.map b) ⟶ A).left at h'
  rw [Category.id_comp] at h'
  rwa [h']


end Colmez.Local.FrameReading
