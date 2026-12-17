import ColmezArithmetic.GoodOriginChart
import ColmezArithmetic.GoodLocalMap

/-!
# The scheme chart contains the zero point over the valuation ring
-/

noncomputable section
namespace Colmez.HodgeChart
open New New.Arakelov NumberField IsLocalRing CategoryTheory AlgebraicGeometry CommRingCat
  TrivSqZeroExt Local.Good
open scoped Classical

attribute [local instance] periodPrime

variable {L : Type} [Field L] [NumberField L] {n : ℕ} {C : HodgeChart L n}
    {p : Nat.Primes} {φ : L →+* PadicAlgCl p.val} (D : C.OriginChart p φ)

theorem OriginChart.lands :
    LandsIn (0 : Over.mk (Spec.map (ofHom (integralAt p φ))) ⟶ C.A).left D.W := by
  have hu : IsUnit (integralAt p φ D.g) :=
    (residue_ne_zero_iff_isUnit _).mp fun h => D.unit ((reductionAt_zero p φ _).mp h)
  let S := Localization.Away D.g
  let ρ : S →+* valRingCp p.val := IsLocalization.Away.lift D.g hu
  let ψ := ρ.comp (fstHom S S S).toRingHom
  have h : Spec.map (ofHom ψ) ≫ algDualBase L S = Spec.map (ofHom (integralAt p φ)) := by
    rw [algDualBase,intDualBase,← Spec.map_comp,← Spec.map_comp]
    rw [← CommRingCat.ofHom_comp,dualMap_comp_inlHom]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change ρ (algebraMap (𝓞 L) S x) = integralAt p φ x
    exact RingHom.congr_fun (IsLocalization.Away.lift_comp D.g hu) x
  rw [← comp_zero_left (A := C.A) _ h]
  exact D.zero.comp _

end Colmez.HodgeChart
