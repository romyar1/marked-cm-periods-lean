import ColmezArithmetic.GoodPointCopies

/-!
# Addition and doubling of the universal formal point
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

variable [Fintype T]

def sumSeries : T → MvPowerSeries (Triple T) R := Q.coords (Q.point 0 + Q.point 1)

def doubleSeries : T → MvPowerSeries T R := Q.coords (Q.universal + Q.universal)

theorem sum_zero (t : T) : (Q.sumSeries t).constantCoeff = 0 :=
  Q.coords_zero ((Q.point_based 0).add (Q.point_based 1)) t

omit [Fintype T] in
theorem double_zero (t : T) : (Q.doubleSeries t).constantCoeff = 0 :=
  Q.coords_zero (Q.universal_based.add Q.universal_based) t

theorem sum_linear : Tate.FormalInverse.jac Q.sumSeries =
    Tate.FormalInverse.jac (fun i => block (R := R) 0 i + block 1 i) := by
  refine jac_of_axes Q.sum_zero (fun _ => by simp [block]) (fun k t => ?_)
  have hs := hasSubst_of_constantCoeff_zero (axis_zero (R := R) (T := T) k)
  rw [sumSeries,← Q.coords_change ((Q.point_based 0).add (Q.point_based 1)) (axis_zero k),
    comp_add,Q.point_axis,Q.point_axis,subst_add hs]
  simp only [block,subst_X hs]
  fin_cases k <;> simp [axis,Q.universal_coord,Q.zero_coords]

theorem double_pair (t : T) :
    (Q.sumSeries t).subst (pair (R := R)) = Q.doubleSeries t := by
  rw [sumSeries,← Q.coords_change ((Q.point_based 0).add (Q.point_based 1)) pair_zero,
    comp_add,Q.point_pair 0 (by decide),Q.point_pair 1 (by decide)]
  rfl

theorem double_linear [DecidableEq T] (t j : T) :
    coeff (Finsupp.single j 1) (Q.doubleSeries t) = if j = t then 2 else 0 := by
  rw [← Q.double_pair]
  exact jac_double Q.sum_zero Q.sum_linear t j

theorem double_value {y : disc b I ⟶ A} (hy : Based y) (t : T) :
    (Q.doubleSeries t).subst (Q.coords y) = Q.coords (y + y) t := by
  rw [doubleSeries,← Q.coords_change (Q.universal_based.add Q.universal_based)
    (Q.coords_zero hy),comp_add,Q.recover hy]

end Chart

end Colmez.Local.SeriesPoint
