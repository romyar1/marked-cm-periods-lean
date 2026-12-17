import ColmezArithmetic.GoodPointChart

/-!
# The universal point of the smooth scheme and substitution in its coordinates
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open PointFn

variable {R I T : Type} [CommRing R] {B : CommRingCat}
    {b : B ⟶ of R} {A : Over (Spec B)} [AddObj A]

namespace Chart
variable (Q : Chart b A T)

theorem exists_universal : ∃ y : disc b T ⟶ A, Based y ∧ ∀ t, Q.coords y t = X t := by
  obtain ⟨y,⟨hb,_,he,h₀⟩,_⟩ := existsUnique_formalPoint Q.affine Q.etale
    (b := b) (0 : Over.mk (Spec.map b) ⟶ A).w Q.zero
  refine ⟨Over.homMk y hb,Over.OverMorphism.ext h₀,fun t => ?_⟩
  change ofSection (Q.z t) _ y - C (Q.center t) = X t
  rw [he,center,add_sub_cancel_left]

def universal : disc b T ⟶ A := Q.exists_universal.choose

theorem universal_based : Based Q.universal := Q.exists_universal.choose_spec.1

theorem universal_coord (t : T) : Q.coords Q.universal t = X t :=
  Q.exists_universal.choose_spec.2 t

variable [IsLocalRing R]

theorem eq_of_coords {x y : disc b I ⟶ A} (hx : Based x) (hy : Based y)
    (h : ∀ t, Q.coords x t = Q.coords y t) : x = y := by
  obtain ⟨_,_,hu⟩ := existsUnique_formalPoint_of_coords Q.affine Q.etale (b := b)
    (0 : Over.mk (Spec.map b) ⟶ A).w Q.zero (fun t => ofSection (Q.z t) _ x.left)
    (Q.constant_value hx)
  have he (t : T) : ofSection (Q.z t) _ y.left = ofSection (Q.z t) _ x.left :=
    sub_left_inj.mp (h t).symm
  refine Over.OverMorphism.ext ((hu _ ⟨x.w,Q.lands hx,fun _ => rfl,?_⟩).trans
    (hu _ ⟨y.w,Q.lands hy,he,?_⟩).symm)
  · exact congrArg CommaMorphism.left (show origin b I ≫ x = 0 from hx)
  exact congrArg CommaMorphism.left (show origin b I ≫ y = 0 from hy)

variable [Fintype T]

theorem recover {y : disc b I ⟶ A} (hy : Based y) :
    change b (Q.coords y) (Q.coords_zero hy) ≫ Q.universal = y := by
  apply Q.eq_of_coords (Q.universal_based.change _) hy
  intro t
  rw [Q.coords_change Q.universal_based,Q.universal_coord,subst_X
    (hasSubst_of_constantCoeff_zero (Q.coords_zero hy))]

end Chart

end Colmez.Local.SeriesPoint
