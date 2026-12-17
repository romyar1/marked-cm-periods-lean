import ColmezArithmetic.SeparationExpansionTower

/-!
# Lifting the CM action and field transitions to the valuative arcs

The compatibility of points over the number fields uniquely
determines the corresponding arrows of the pulled-back models.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase.FibreMap
variable {M N : ℕ} {D : PowerBase M} {D' : PowerBase N}
    {E : Type} [Field E] [CMType E]
    {X : PullbackModel E M D.Sections D.J} {Y : PullbackModel E N D'.Sections D'.J}
    {b : D.FibreMap X} {b' : D'.FibreMap Y}

lemma generic_base (z : TorusSpace E) : atGeneric X.u.expMap z ≫ X.A.hom = X.arc.genericPt :=
  Over.w (toUnit (Over.mk X.arc.genericPt) ≫ X.u.expMap z)

set_option maxHeartbeats 800000 in
theorem lift_points (m : D'.A.left ⟶ D.A.left)
    (u : Spec (of Y.O) ⟶ Spec (of X.O)) (hu : Y.arc.genericPt ≫ u = X.arc.genericPt)
    (hw : (b'.π.left ≫ m) ≫ D.A.hom = (Y.A.hom ≫ u) ≫ b.base)
    (f : TorusSpace E → TorusSpace E) (he : ∀ z, b.point (f z) = b'.point z ≫ m) :
    ∃ g : Y.A.left ⟶ X.A.left, g ≫ b.π.left = b'.π.left ≫ m ∧
      ∀ z, atGeneric X.u.expMap (f z) = atGeneric Y.u.expMap z ≫ g := by
  refine ⟨b.change.isPullback.lift _ _ hw,b.change.isPullback.lift_fst _ _ _,fun z => ?_⟩
  apply b.change.isPullback.hom_ext
  · rw [Category.assoc,b.change.isPullback.lift_fst,← Category.assoc]
    exact he z
  · rw [Category.assoc,b.change.isPullback.lift_snd,← Category.assoc,generic_base,generic_base,hu]

theorem IntegralAction.lift {a : 𝓞 E} {m : 𝓞 E → (D.A ⟶ D.A)} (h : b.IntegralAction m) :
    ∃ g : X.A.left ⟶ X.A.left, g ≫ b.π.left = b.π.left ≫ (m a).left ∧
      ∀ z, atGeneric X.u.expMap (diagonal a z) = atGeneric X.u.expMap z ≫ g := by
  refine lift_points (b := b) (b' := b) _ (𝟙 _) (Category.comp_id _)
    (by rw [Category.assoc,Over.w,Category.comp_id,b.change.isPullback.w]) (diagonal a) ?_
  · intro z
    rw [point,point,Category.assoc]
    exact h a z

variable {D₁ : PowerBase 1} {X₁ : PullbackModel E 1 D₁.Sections D₁.J}
    {b₁ : D₁.FibreMap X₁} {p : D.A.left ⟶ D₁.A.left}

theorem IdentitySquare.realizes (hp : b₁.IdentitySquare b p)
    {m : 𝓞 E → (D.A ⟶ D.A)} (h : b.IntegralAction m) (a : 𝓞 E) :
    b₁.Realizes b ((m a).left ≫ p) a := by
  obtain ⟨u,hu,he⟩ := hp
  obtain ⟨g,hg,ha⟩ := h.lift (a := a)
  refine ⟨g ≫ u,?_,fun z => ?_⟩
  · rw [Category.assoc,hu,← Category.assoc,hg,Category.assoc]
  · rw [he,ha,Category.assoc]

/-- An extension of the valuation rings over the given field arrow. -/
def Extends (b₁ : D₁.FibreMap X₁) (b : D.FibreMap X) (f : Spec (of D.k) ⟶ Spec (of D₁.k)) : Prop :=
  ∃ u : Spec (of X.O) ⟶ Spec (of X₁.O), X.arc.genericPt ≫ u = X₁.arc.genericPt ∧
    u ≫ b₁.base = b.base ≫ f

variable {f : Spec (of D.k) ⟶ Spec (of D₁.k)}

lemma Extends.fields (h : b₁.Extends b f) :
    specMap b.embedding ≫ f = specMap b₁.embedding := by
  obtain ⟨u,hu,hw⟩ := h
  rw [← base_map,← base_map,Category.assoc,← hw,← Category.assoc,hu]

theorem Extends.square (h : b₁.Extends b f)
    (hp : p ≫ D₁.A.hom = D.A.hom ≫ f) (he : ∀ z, b₁.point z = b.point z ≫ p) :
    b₁.IdentitySquare b p := by
  obtain ⟨u,hu,hw⟩ := h
  refine lift_points (b := b₁) (b' := b) p u hu ?_ id he
  rw [Category.assoc,hp,← Category.assoc,b.change.isPullback.w,Category.assoc,Category.assoc,hw]

end PowerBase.FibreMap
end Colmez.Vacuum
