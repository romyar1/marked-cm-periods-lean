import ColmezArithmetic.GoodPointUniversal
import ColmezArithmetic.GoodPointLinear

/-!
# The universal series point in three copies and restriction to a single copy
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

omit [IsLocalRing R] in
theorem based_zero : Based (0 : disc b I ⟶ A) := comp_zero _

omit [IsLocalRing R] in
theorem zero_coords (t : T) : Q.coords (0 : disc b I ⟶ A) t = 0 := by
  let f : disc b I ⟶ Over.mk (Spec.map b) := Over.homMk (Spec.map
    (ofHom (C (σ := I) (R := R)))) (by
      change Spec.map _ ≫ Spec.map b = Spec.map _
      rw [← Spec.map_comp])
  have he := isRegularOn_ofSection (Q.z t) (ofHom (C (σ := I) (R := R)))
    (0 : Over.mk (Spec.map b) ⟶ A).left Q.zero
  change ofSection (Q.z t) _ (f ≫ (0 : Over.mk (Spec.map b) ⟶ A)).left =
    C (Q.center t) at he
  rw [comp_zero] at he
  exact sub_eq_zero.mpr he

variable [Fintype T]

def point (k : Fin 3) : disc b (Triple T) ⟶ A :=
  change b (block k) (fun _ => by simp [block]) ≫ Q.universal

omit [IsLocalRing R] in
theorem point_based (k : Fin 3) : Based (Q.point k) := Q.universal_based.change _

theorem point_coord (k : Fin 3) (t : T) : Q.coords (Q.point k) t = X (k,t) := by
  rw [point,Q.coords_change Q.universal_based,Q.universal_coord,
    subst_X (block_subst k)]
  rfl

theorem change_point {v : Triple T → MvPowerSeries I R} (hv : ∀ i, (v i).constantCoeff = 0)
    (k : Fin 3) (t : T) : Q.coords (change b v hv ≫ Q.point k) t = v (k,t) := by
  rw [Q.coords_change (Q.point_based k),Q.point_coord,
    subst_X (hasSubst_of_constantCoeff_zero hv)]

theorem point_axis (k l : Fin 3) :
    change b (axis k) (axis_zero k) ≫ Q.point l = if l = k then Q.universal else 0 := by
  by_cases h : l = k
  · rw [ite_eq_left h]
    apply Q.eq_of_coords ((Q.point_based l).change _) Q.universal_based
    intro t
    rw [Q.change_point,Q.universal_coord]
    simp [axis,h]
  rw [ite_eq_right h]
  apply Q.eq_of_coords ((Q.point_based l).change _) based_zero
  intro t
  rw [Q.change_point,Q.zero_coords]
  simp [axis,h]

theorem point_pair (k : Fin 3) (hk : k ≠ 2) :
    change b pair pair_zero ≫ Q.point k = Q.universal := by
  apply Q.eq_of_coords ((Q.point_based k).change _) Q.universal_based
  intro t
  rw [Q.change_point,Q.universal_coord]
  simp [pair,hk]

end Chart

end Colmez.Local.SeriesPoint
