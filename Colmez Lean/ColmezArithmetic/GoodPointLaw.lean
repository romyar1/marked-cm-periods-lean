import ColmezArithmetic.GoodPointSum
import ColmezArithmetic.GoodLocalMap

/-!
# The integral formal law of an actual smooth scheme at its origin
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open Good Ordinary SmoothChart

variable {T : Type} [Fintype T] {p : ℕ} [Fact p.Prime] {B : CommRingCat}
    {b : B ⟶ of (valRingCp p)} {A : Over (Spec B)} [AddObj A]

namespace Chart
variable (Q : Chart b A T)

theorem blockwise_zero (j : Triple T) :
    (blockwise Q.doubleSeries j).constantCoeff = 0 :=
  constantCoeff_subst_eq_zero (block_subst _) (fun _ => by simp [block]) (Q.double_zero _)

theorem point_double (k : Fin 3) :
    change b (blockwise Q.doubleSeries) Q.blockwise_zero ≫ Q.point k = Q.point k + Q.point k := by
  apply Q.eq_of_coords ((Q.point_based k).change _) ((Q.point_based k).add (Q.point_based k))
  intro t
  rw [Q.change_point,← Q.double_value (Q.point_based k)]
  have he : Q.coords (Q.point k) = block k := funext (Q.point_coord k)
  rw [he]
  rfl

theorem double_commutes (t : T) :
    (Q.doubleSeries t).subst Q.sumSeries = (Q.sumSeries t).subst (blockwise Q.doubleSeries) := by
  rw [sumSeries,Q.double_value ((Q.point_based 0).add (Q.point_based 1)),
    ← Q.coords_change ((Q.point_based 0).add (Q.point_based 1)) Q.blockwise_zero,
    comp_add,Q.point_double,Q.point_double,add_add_add_comm]

/-- The raw integral law is obtained by adding universal series
points in the abelian scheme and reading the centred coordinates. -/
def integralLaw [DecidableEq T] : IntegralLaw T p where
  D := Q.doubleSeries
  A := Q.sumSeries
  zeroD := Q.double_zero
  zeroA := Q.sum_zero
  firstD := Q.double_linear
  firstA := Q.sum_linear
  commutes := Q.double_commutes

end Chart

end Colmez.Local.SeriesPoint
