import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.GroupScheme.Tate.FormalInverse

/-!
# Substitution of power series in points of a scheme over an arbitrary base
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

variable {R I J : Type} [CommRing R] {B : CommRingCat} (b : B ⟶ of R)

abbrev disc (I : Type) : Over (Spec B) := Over.mk
  (Spec.map (b ≫ ofHom (C (σ := I) (R := R))))

def origin (I : Type) : Over.mk (Spec.map b) ⟶ disc b I :=
  Over.homMk (Spec.map (ofHom (constantCoeff (σ := I) (R := R)))) (by
    change _ ≫ Spec.map (b ≫ ofHom (C (σ := I) (R := R))) = Spec.map b
    rw [← Spec.map_comp,Category.assoc]
    have h : ofHom (C (σ := I) (R := R)) ≫ ofHom constantCoeff = 𝟙 _ := by
      ext x
      change constantCoeff (C (σ := I) (R := R) x) = x
      rw [constantCoeff_C]
    rw [h,Category.comp_id])

variable [Fintype I] (v : I → MvPowerSeries J R) (hv : ∀ i, (v i).constantCoeff = 0)

def change : disc b J ⟶ disc b I :=
  Over.homMk (Spec.map (ofHom (substAlgHom (R := R)
    (hasSubst_of_constantCoeff_zero hv)).toRingHom)) (by
      change _ ≫ Spec.map (b ≫ ofHom (C (σ := I) (R := R))) = Spec.map (b ≫ ofHom (C (σ := J) (R := R)))
      rw [← Spec.map_comp,Category.assoc]
      have h : ofHom (C (σ := I) (R := R)) ≫ ofHom (substAlgHom (R := R)
          (hasSubst_of_constantCoeff_zero hv)).toRingHom = ofHom (C (σ := J) (R := R)) := by
        refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
        change (substAlgHom (R := R) (hasSubst_of_constantCoeff_zero hv)) (C x) = C x
        rw [substAlgHom_apply,subst_C]
      rw [h])

theorem origin_change : origin b J ≫ change b v hv = origin b I := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun f => ?_)
  change constantCoeff ((substAlgHom (R := R) (hasSubst_of_constantCoeff_zero hv)) f) =
    constantCoeff f
  rw [substAlgHom_apply]
  have hs := hasSubst_of_constantCoeff_zero hv
  have h := constantCoeff_subst_eq_zero hs hv (f := f - C f.constantCoeff) (by simp)
  rwa [subst_sub hs,subst_C,map_sub,constantCoeff_C,sub_eq_zero] at h

end Colmez.Local.SeriesPoint
