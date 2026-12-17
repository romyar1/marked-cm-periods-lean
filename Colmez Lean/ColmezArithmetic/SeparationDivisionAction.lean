import ColmezArithmetic.SeparationVacuumGeneric

/-!
# CM multiplication on the division sections

Commutation on the complex generic point implies the corresponding
identity of sections over the valuative arc. Only the integral CM
action on the model over the number field is required.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
namespace PowerBase
variable {N : ℕ} {D : PowerBase N} {E : Type} [Field E] [CMType E] [WeilData E]
    {X : PullbackModel E N D.Sections D.J} (i : D.FibreMap X)

def FibreMap.IntegralAction (m : 𝓞 E → (D.A ⟶ D.A)) : Prop :=
  ∀ (a : 𝓞 E) (v : TorusSpace E),
    atGeneric X.u.expMap (diagonal a v) ≫ i.projection =
      atGeneric X.u.expMap v ≫ i.projection ≫ (m a).left

omit [WeilData E] in
set_option maxHeartbeats 600000 in
theorem FibreMap.multiply {m : 𝓞 E → (D.A ⟶ D.A)} (h : i.IntegralAction m) {z : D.Points} {v : TorusSpace E}
    (hz : i.change.pullSection z = X.u.expMap v) (a : 𝓞 E) :
    i.change.pullSection (z ≫ (m a)) = X.u.expMap (diagonal a v) := by
  apply bijective_restrict_genericPt.1
  apply i.change.pointEquiv.injective
  apply Over.OverMorphism.ext
  change (toUnit (Over.mk X.arc.genericPt) ≫ i.change.pullSection (z ≫ (m a))).left ≫
    i.projection = atGeneric X.u.expMap (diagonal a v) ≫ i.projection
  rw [h a v]
  simp only [atGeneric,Over.comp_left,Category.assoc,FibreMap.projection,← hz,
    i.change.pullSection_comp,i.change.pullSection_comp_assoc]

end PowerBase
end Colmez.Vacuum
