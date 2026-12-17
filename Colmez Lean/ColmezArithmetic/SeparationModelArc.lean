import ColmezArithmetic.SeparationModelField
import ColmezArithmetic.SeparationModelTheta
import Lib.Shimura.AbelianScheme.LinearModelCoefficients

/-!
# Factoring a marked arc through a division field

Fix an extension of the coefficient field mapping into the same
valuation ring. Base change produces the new projection. Pulling
the original line identification along multiplication by N gives
a normalized theta system on precisely this arc.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase.FibreMap
variable {D : PowerBase 1} {k : Type} [Field k] (f : D.k →+* k)
    {E : Type} [Field E] [CMType E] {X : PullbackModel E 1 D.Sections D.J}
    (b : D.FibreMap X) (α : Spec (of X.O) ⟶ Spec (of k))

structure Factor where
  compatible : α ≫ specMap f = b.base
  π : (Over.map α).obj X.A ⟶ D.extendedA f
  change : IsGroupBaseChange (R := ℤ) α π
  fac : π.left ≫ (D.projection f).left = b.π.left

def factorThrough (h : α ≫ specMap f = b.base) : Factor f b α :=
  let q := ModelDescent.factor_linear_base_change α (specMap f) h b.change
  ⟨h,q.choose,q.choose_spec.1,q.choose_spec.2⟩

namespace Factor
variable {f b α} (P : Factor f b α) (N : ℕ) {j : D.I} (V : b.LocalFrame j)

lemma power_square :
    (N • 𝟙 X.A).left ≫ b.π.left = P.π.left ≫ D.multiple f N := by
  rw [PowerBase.multiple,← Category.assoc,← P.change.nsmul_id_comp,Category.assoc,P.fac]

lemma inside (hj : LandsIn (b.point 0) (D.L.opens j)) :
    LandsIn (atGeneric X.u.expMap 0 ≫ P.π.left) ((D.powerLine f N).opens j) := by
  apply landsIn_preimage.mpr
  rw [Category.assoc,← P.power_square,← Category.assoc,← X.dilate_point,map_zero]
  exact hj

lemma over_zero : atGeneric X.u.expMap 0 ≫ (N • 𝟙 X.A).left = atGeneric X.u.expMap 0 := by
  rw [← X.dilate_point,map_zero]

variable [NumberField k]

set_option maxHeartbeats 1350000 in
def cover (hv : V.factor 0 = 1) : (D.expand f N).Cover E X.A j where
  base := α
  π := P.π
  change := by
    refine ⟨P.change.isPullback,?_⟩
    intro T
    let q := P.change.pointEquiv (T := T)
    exact ⟨q.map_add,fun n x => map_zsmul q n x⟩
  I := X.I
  L := X.L.pull (N • 𝟙 X.A).left
  U := X.u
  χ := X.χ ∘ dilate E N
  θ := X.θ ∘ dilate E N
  coords := X.dilate_coords N
  u := fun jk B t => V.u jk B (t ≫ (N • 𝟙 X.A).left)
  frame := by
    have h := Line.pull V.lift.1 (N • 𝟙 X.A).left
    rw [← LineBundle.pull_comp,P.power_square,LineBundle.pull_comp] at h
    exact h
  i := V.i
  nonzero := by simpa using V.nonzero
  inside := P.inside N V.inside
  rigid := by
    simp only [Function.comp_apply,map_zero,over_zero]
    exact hv

end Factor
end PowerBase.FibreMap
end Colmez.Vacuum
