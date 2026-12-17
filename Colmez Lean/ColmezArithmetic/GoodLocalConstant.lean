import ColmezArithmetic.GoodReadingPair
import ColmezArithmetic.GoodReadingCenter

/-!
# Taylor expansion of a constant point over the coefficient field
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint
open scoped MonoidalCategory

variable {I : Type} [Fintype I] {X : Scheme.{0}} (x : Spec (of ℂ) ⟶ X)

theorem TaylorPoint.constant :
    TaylorPoint (specMap (C (σ := I)) ≫ x) (fun _ => x) := by
  refine ⟨?_,fun v => ?_⟩
  · intro D g _ hg
    exact ⟨Filter.Eventually.of_forall (fun _ => hg),analyticAt_const⟩
  rw [← Category.assoc]
  have he : specMap (rayMap v) ≫ specMap C = specMap PowerSeries.C := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (rayMap_C v)))
  rw [he]
  exact constant_taylorArc x


end Colmez.Local.FrameReading
