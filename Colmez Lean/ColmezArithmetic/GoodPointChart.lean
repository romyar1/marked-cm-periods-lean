import ColmezArithmetic.GoodPointMap
import Lib.Shimura.AbelianScheme.FormalPoint

/-!
# Centred series coordinates at the zero section over a local ring
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open PointFn

variable {R I J T : Type} [CommRing R] {B : CommRingCat} {b : B ⟶ of R}
    {A : Over (Spec B)} [AddObj A]

structure Chart (b : B ⟶ of R) (A : Over (Spec B)) [AddObj A] (T : Type) where
  W : A.left.Opens
  z : T → Γ(A.left,W)
  affine : IsAffineOpen W
  etale : IsEtaleChart A.hom W z
  zero : LandsIn (0 : Over.mk (Spec.map b) ⟶ A).left W

def Based (y : disc b I ⟶ A) : Prop := origin b I ≫ y = 0

theorem Based.add {x y : disc b I ⟶ A} (hx : Based x) (hy : Based y) : Based (x + y) := by
  unfold Based at *
  rw [comp_add,hx,hy,add_zero]

theorem Based.change [Fintype I] {x : disc b I ⟶ A} (hx : Based x)
    {v : I → MvPowerSeries J R} (hv : ∀ i, (v i).constantCoeff = 0) :
    Based (change b v hv ≫ x) := by
  unfold Based
  rw [← Category.assoc,origin_change]
  exact hx

namespace Chart

variable (Q : Chart b A T) {y : disc b I ⟶ A}

def center (t : T) : R := ofSection (Q.z t) _ (0 : Over.mk (Spec.map b) ⟶ A).left

def coords (y : disc b I ⟶ A) (t : T) : MvPowerSeries I R :=
  ofSection (Q.z t) _ y.left - C (Q.center t)

variable [IsLocalRing R]

theorem lands (hy : Based y) : LandsIn y.left Q.W := by
  let φ := ofHom (constantCoeff (σ := I) (R := R))
  have hl : LandsIn (Spec.map φ ≫ y.left) Q.W := by
    change LandsIn (origin b I ≫ y).left Q.W
    rw [show origin b I ≫ y = 0 from hy]
    exact Q.zero
  have : IsLocalHom φ.hom := ⟨fun _ h => MvPowerSeries.isUnit_iff_constantCoeff.mpr h⟩
  rw [landsIn_iff_mem] at hl ⊢
  exact (Spec_closedPoint (f := φ)) ▸ hl

theorem constant_value (hy : Based y) (t : T) :
    constantCoeff (ofSection (Q.z t) _ y.left : MvPowerSeries I R) = Q.center t := by
  have he := isRegularOn_ofSection (Q.z t) (ofHom (constantCoeff (σ := I) (R := R))) y.left
    (Q.lands hy)
  change _ = (constantCoeff (ofSection (Q.z t) _ y.left : MvPowerSeries I R)) at he
  rw [← he]
  change ofSection (Q.z t) _ (origin b I ≫ y).left = _
  rw [show origin b I ≫ y = 0 from hy]
  rfl

theorem coords_zero (hy : Based y) (t : T) : (Q.coords y t).constantCoeff = 0 := by
  rw [coords,map_sub,Q.constant_value hy,constantCoeff_C,sub_self]

theorem coords_change [Fintype I] (hy : Based y) {v : I → MvPowerSeries J R}
    (hv : ∀ i, (v i).constantCoeff = 0) (t : T) :
    Q.coords (change b v hv ≫ y) t = (Q.coords y t).subst v := by
  have hs := hasSubst_of_constantCoeff_zero hv
  rw [coords,coords,subst_sub hs,subst_C]
  congr 1
  rw [← substAlgHom_apply hs]
  exact isRegularOn_ofSection (Q.z t) (ofHom (substAlgHom (R := R) hs).toRingHom) y.left
    (Q.lands hy)

end Chart

end Colmez.Local.SeriesPoint
