import ColmezArithmetic.SeparationWeilCubical
import New.Derivatives.Vacuum.PrincipalThetaModel

/-!
# The integral principal theta model with its prescribed origin frame
-/

noncomputable section
namespace Colmez.Vacuum.IntegralSection

open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))}
    [IsAbelianScheme A] (H : IntegralSection A)
    (k : H.I) (hk : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left (H.bundle.opens k))


omit [NumberField L] in
include hk in
theorem rigid_frame : (H.bundle.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left).IsFrame
    (fun i => (H.bundle.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left).transition i k) := by
  let N := H.bundle.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left
  have hl {T : CommRingCat} (z : Spec T ⟶ Spec (of (𝓞 L))) : LandsIn z (N.opens k) :=
    landsIn_preimage.mpr (LandsIn.comp hk z)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i T D f z hz
    exact N.regular i k f z (landsIn_inf.mpr ⟨hz,hl z⟩)
  · intro i j T z hi hj
    exact (N.transition_trans i j k T z hi hj (hl z)).symm
  · intro i T z hi
    exact N.isUnit_transition hi (hl z)

omit [NumberField L] in
theorem symmetric_line (par : H.bundle.picClass.ParallelogramLaw) :
    (H.bundle.pull (-𝟙 A).left).IsIsomorphic H.bundle := by
  apply LineBundle.picClass_eq_iff.mp
  have h := par 0 (𝟙 A)
  rw [zero_add,zero_sub,smul_add,add_comm (2 • H.bundle.picClass.atPoint (0 : A ⟶ A)),
    add_left_inj,two_smul,add_right_inj] at h
  simpa only [Pic.atPoint,Over.id_left,Pic.pull_picClass,LineBundle.pull_id] using h

def principal_model (hk : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left (H.bundle.opens k)) (par : H.bundle.picClass.ParallelogramLaw) : PrincipalThetaModel L where
  group := A
  chart := H.I
  line := H.bundle
  rigidification i := (H.bundle.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left).transition i k
  rigidified := H.rigid_frame k hk
  symmetric := H.symmetric_line par
  basis := H.basis

end Colmez.Vacuum.IntegralSection
