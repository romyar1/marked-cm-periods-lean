import ColmezArithmetic.GoodPointSum

/-!
# Integral endomorphisms from the action on the universal point
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open PointFn Ordinary SmoothChart

variable {R I T : Type} [CommRing R] [IsLocalRing R] {B : CommRingCat}
    {b : B ⟶ of R} {A : Over (Spec B)} [AddObj A]

namespace Chart
variable (Q : Chart b A T)

variable {O : Type} [Ring O] [ModuleObj O A] (a : O)

omit [IsLocalRing R] in
theorem scalar_based : Based (a • Q.universal) := by
  unfold Based
  rw [ModuleObj.comp_smul,show origin b T ≫ Q.universal = 0 from Q.universal_based,smul_zero]

def scalar : T → MvPowerSeries T R := Q.coords (a • Q.universal)

theorem scalar_zero (t : T) : (Q.scalar a t).constantCoeff = 0 :=
  Q.coords_zero (Q.scalar_based a) t

variable [Fintype T]

theorem scalar_value {y : disc b I ⟶ A} (hy : Based y) (t : T) :
    (Q.scalar a t).subst (Q.coords y) = Q.coords (a • y) t := by
  rw [scalar,← Q.coords_change (Q.scalar_based a) (Q.coords_zero hy),
    ModuleObj.comp_smul,Q.recover hy]

theorem scalar_commutes (t : T) :
    (Q.doubleSeries t).subst (Q.scalar a) = (Q.scalar a t).subst Q.doubleSeries := by
  rw [scalar,doubleSeries]
  exact (Q.double_value (Q.scalar_based a) t).trans (by
    rw [← smul_add]
    exact (Q.scalar_value a (Q.universal_based.add Q.universal_based) t).symm)

end Chart

end Colmez.Local.SeriesPoint
