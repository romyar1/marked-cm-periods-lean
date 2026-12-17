import ColmezArithmetic.SeparationModelArc

/-!
# CM multiplication and division points after field extension

Both are checked by the two projections of the cartesian square.
Thus the generator need only be located on the original variety,
as a point with values in the division field.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {D : PowerBase 1} {k : Type} [Field k] {f : D.k →+* k}
    {E : Type} [Field E] [CMType E] {X : PullbackModel E 1 D.Sections D.J}
    {b : D.FibreMap X} {α : Spec (of X.O) ⟶ Spec (of k)}

abbrev fieldPoint (t : Spec (of k) ⟶ D.A.left) (ht : t ≫ D.A.hom = specMap f) :
    𝟙_ (Over (Spec (of k))) ⟶ D.extendedA f :=
  (isGroupBaseChange_counit (O := ℤ) (A := D.A) (specMap f)).pointEquiv.symm
    (Over.homMk t (by simpa using ht))

lemma fieldPoint_projection (t : Spec (of k) ⟶ D.A.left) (ht : t ≫ D.A.hom = specMap f) :
    (fieldPoint t ht).left ≫ (D.projection f).left = t := by
  let P := isGroupBaseChange_counit (O := ℤ) (A := D.A) (specMap f)
  let u : (Over.map (specMap f)).obj (𝟙_ (Over (Spec (of k)))) ⟶ D.A :=
    Over.homMk t (by simpa using ht)
  exact congrArg CommaMorphism.left (P.pointEquiv.apply_symm_apply u)

namespace FibreMap.Factor
variable (P : Factor f b α)

lemma point_base (z : TorusSpace E) :
    (atGeneric X.u.expMap z ≫ P.π.left) ≫ (D.extendedA f).hom = X.arc.genericPt ≫ α := by
  rw [Category.assoc,P.change.isPullback.w,← Category.assoc,generic_base]

set_option maxHeartbeats 900000 in
theorem action [ModuleObj (𝓞 E) D.A]
    (h : b.IntegralAction (fun a => a • 𝟙 D.A)) (a : 𝓞 E) (z : TorusSpace E) :
    atGeneric X.u.expMap (diagonal a z) ≫ P.π.left =
      atGeneric X.u.expMap z ≫ P.π.left ≫ (a • 𝟙 (D.extendedA f)).left := by
  let Q := isGroupBaseChange_counit (O := 𝓞 E) (A := D.A) (specMap f)
  apply Q.isPullback.hom_ext
  · rw [Category.assoc,P.fac,Category.assoc,Category.assoc,Q.smul_id_comp,
      ← Category.assoc P.π.left,P.fac]
    exact h a z
  · rw [← Category.assoc (atGeneric X.u.expMap z),Category.assoc _ (a • 𝟙 (D.extendedA f)).left,
      Over.w,P.point_base,P.point_base]

theorem marked (t : Spec (of k) ⟶ D.A.left) (ht : t ≫ D.A.hom = specMap f)
    {z : TorusSpace E} (h : b.point z = X.arc.genericPt ≫ α ≫ t) :
    atGeneric X.u.expMap z ≫ P.π.left = X.arc.genericPt ≫ α ≫ (fieldPoint t ht).left := by
  apply (isGroupBaseChange_counit (O := ℤ) (A := D.A) (specMap f)).isPullback.hom_ext
  · rw [Category.assoc,P.fac,Category.assoc,Category.assoc,fieldPoint_projection]
    exact h
  · rw [P.point_base,Category.assoc,Category.assoc,Over.w]
    change X.arc.genericPt ≫ α = X.arc.genericPt ≫ α ≫ 𝟙 _
    rw [Category.comp_id]

end FibreMap.Factor
end PowerBase
end Colmez.Vacuum
