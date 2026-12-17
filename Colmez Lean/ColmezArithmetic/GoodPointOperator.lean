import ColmezArithmetic.GoodPointTangent
import ColmezArithmetic.GoodPointScalar

/-!
# Differentiating the endomorphism of a universal point
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open TrivSqZeroExt Tate.FormalInverse
open scoped Matrix

variable {R K T : Type} [CommRing R] [IsLocalRing R] [CommRing K] [Fintype T]
    {B : CommRingCat} {A : Over (Spec B)} [AddObj A] {b : B ⟶ of R}
    {O : Type} [Ring O] [ModuleObj O A] (Q : Chart b A T) (φ : R →+* K) (v : T → K)

theorem Chart.scalar_jac (a : O) (t : T) :
    ((jac (Q.scalar a)).map φ *ᵥ v) t =
      (tangentCoords Q.z (a • (jetPoint b φ v ≫ Q.universal)) t).snd := by
  rw [← jet_snd,← ModuleObj.comp_smul,Q.jet_coords φ v (Q.scalar_based a)]
  rfl

theorem Chart.scalar_jac_of_point (a : O) (v' : T → K)
    (h : a • (jetPoint b φ v ≫ Q.universal) = jetPoint b φ v' ≫ Q.universal) :
    (jac (Q.scalar a)).map φ *ᵥ v = v' := by
  funext t
  rw [Q.scalar_jac,h,Q.jet_universal,snd_inr]

end Colmez.Local.SeriesPoint
