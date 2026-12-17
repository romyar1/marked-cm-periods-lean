import ColmezArithmetic.SeparationModelField
import Lib.Shimura.AbelianScheme.LinearModelCoefficients

/-!
# The coefficient extension over the original Hodge chart

The cartesian square at level one composes with the change of
coefficient field. The resulting line is the prescribed pullback
of the very same integral line, including its polarization.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

private lemma change_add {S S' : Scheme.{0}} {R : Type} [Ring R]
    {A : Over S} [AddObj A] [ModuleObj R A] {A' : Over S'} [AddObj A'] [ModuleObj R A']
    {b : S' ⟶ S} {p : (Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange (R := R) b p)
    {T : Over S'} (x y : T ⟶ A') :
    (Over.map b).map (x + y) ≫ p = (Over.map b).map x ≫ p + (Over.map b).map y ≫ p :=
  h.pointEquiv.map_add x y

namespace IntegralSection.Chart.Framed
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}
    (Z : C.Framed B ρ C' 1 one_ne_zero)
    {k : Type} [Field k] [NumberField k] (f : Z.D.k →+* k) (N : ℕ)

omit [NumberField k] in
theorem extended_chart_base : specMap f ≫ specMap Z.κ = specMap (f.comp Z.κ) :=
  (Spec.map_comp (ofHom Z.κ) (ofHom f)).symm

def upperBase : Spec (of (Z.D.expand f N).k) ⟶ Spec (of (𝓞 L)) :=
  specMap (f.comp Z.κ) ≫ genericBase L

set_option maxHeartbeats 950000 in
theorem extended_chart :
    ∃ p : (Over.map (Z.upperBase f N)).obj (Z.D.expand f N).A ⟶ B.A,
      IsGroupBaseChange (R := ℤ) (B := (Z.D.expand f N).A) (Z.upperBase f N) p ∧
      p.left = (Z.D.projection f).left ≫ Z.p.left := by
  have h : specMap f ≫ specMap Z.κ ≫ genericBase L = specMap (f.comp Z.κ) ≫ genericBase L := by
    rw [← Category.assoc,Z.extended_chart_base]
  obtain ⟨p,hp,he⟩ := ModelDescent.compose_linear_base_changes h
    (isGroupBaseChange_counit (O := ℤ) (A := Z.D.A) (specMap f)) Z.change
  refine ⟨p,⟨hp.isPullback,?_⟩,he⟩
  intro T
  let q : (T ⟶ (Z.D.expand f N).A) →+ ((Over.map (Z.upperBase f N)).obj T ⟶ B.A) :=
    AddMonoidHom.mk' (fun x => (Over.map (Z.upperBase f N)).map x ≫ p)
      (fun x y => change_add hp (T := (show Over (Spec (of k)) from T)) x y)
  exact ⟨q.map_add,fun n x => map_zsmul q n x⟩

abbrev upstairs := (Z.extended_chart f N).choose

abbrev polarization : Pic Z.D.A.left := H.bundle.picClass.pull Z.p.left

abbrev upperClass : Pic (Z.D.expand f N).A.left := H.bundle.picClass.pull (Z.upstairs f N).left

lemma upperClass_eq : Z.upperClass f N = Z.polarization.pull (Z.D.projection f).left := by
  rw [upperClass,upstairs,(Z.extended_chart f N).choose_spec.2]
  rfl

lemma upper_symmetric : (Z.upperClass f N).ParallelogramLaw := by
  rw [Z.upperClass_eq]
  exact Change.symmetric (isGroupBaseChange_counit (O := ℤ) (A := Z.D.A) (specMap f)) Z.symmetric

lemma upper_power : (Z.D.expand f N).L.picClass =
    (Z.upperClass f N).pull ((2 * N) • 𝟙 (Z.D.expand f N).A).left := by
  rw [Z.upperClass_eq]
  exact Z.D.power_line_class f N Z.symmetric (by simpa only [Nat.mul_one] using Z.power)

attribute [local instance] Framed.action

def Adjoint : Prop :=
  ∀ (a : 𝓞 E) ⦃T : Over (Spec (of Z.D.k))⦄ (x y : T ⟶ Z.D.A),
    Z.polarization.pairing (a • x) y = Z.polarization.pairing x (star a • y)

abbrev upperAction : ModuleObj (𝓞 E) (Z.D.expand f N).A :=
  inferInstanceAs (ModuleObj (𝓞 E) (Z.D.extendedA f))

set_option maxHeartbeats 1100000 in
theorem upper_adjoint (h : Z.Adjoint) (a : 𝓞 E)
    (x y : (Z.D.expand f N).A ⟶ (Z.D.expand f N).A) :
    letI : ModuleObj (𝓞 E) (Z.D.expand f N).A := Z.upperAction f N
    (Z.upperClass f N).pairing (a • x) y = (Z.upperClass f N).pairing x (star a • y) := by
  rw [Z.upperClass_eq]
  exact Change.adjoint (isGroupBaseChange_counit (O := 𝓞 E) (A := Z.D.A) (specMap f))
    a (star a) (h a) x y

end IntegralSection.Chart.Framed
end Colmez.Vacuum
