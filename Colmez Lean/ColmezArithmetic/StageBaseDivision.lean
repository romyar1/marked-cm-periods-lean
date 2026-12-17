import ColmezArithmetic.StageBaseChart
import ColmezArithmetic.SeparationModelTorsion

/-!
# Division-point relations in the base-changed chart

The two points have the same base morphism. It is therefore enough to
check the relation after projection to the original scheme.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
attribute [local instance 2000] New.instModuleObjInt
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {K T : Type} [Field K] [NumberField K] [Field T] [NumberField T] [Algebra K T]
    {n : ℕ} {C : HodgeChart K n}
    {H : IntegralSection C.A} {H' : IntegralSection (C.extend T).A}
    {σ : T →+* ℂ} {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]

set_option maxHeartbeats 1100000 in
theorem extend_division
    {X : H.Chart (σ.comp (algebraMap K T)) E}
    {Y : H.Chart ((ρ : ℂ →+* ℂ).comp (σ.comp (algebraMap K T))) (Fibre E ρ)}
    (h : X.MarkedDivision ρ Y)
    {X' : H'.Chart σ E} {Y' : H'.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}
    (hx : ∀ z, (X'.e z).left ≫ (C.projection T).left = (X.e z).left)
    (hy : ∀ z, (Y'.e z).left ≫ (C.projection T).left = (Y.e z).left) :
    X'.MarkedDivision ρ Y' := by
  intro N hN
  have hp : CategoryTheory.IsPullback (C.projection T).left (C.extend T).A.hom
      C.A.hom (intBase K T) := (C.cartesian T).isPullback
  apply hp.hom_ext
  · exact ((hy _).trans (h N hN)).trans
      ((congrArg (fun v => specMap (ρ : ℂ →+* ℂ) ≫ v) (hx _).symm).trans
        (Category.assoc _ _ _).symm)
  · erw [Category.assoc,Over.w,Over.w]
    change complexBase ((ρ : ℂ →+* ℂ).comp σ) =
      specMap (ρ : ℂ →+* ℂ) ≫ complexBase σ
    rw [complexBase,complexBase,specMap,← Spec.map_comp]
    rfl

end Colmez.Vacuum.IntegralSection.Chart
