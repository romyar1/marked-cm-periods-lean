import ColmezArithmetic.SeparationModelDivision
import ColmezArithmetic.SeparationModelHodge

/-!
# Building the framed models at all powers

One model for the [2] pullback, the common polarized CM action,
and an algebraic division point supply the entire marked model
for that denominator.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart.Framed
attribute [local instance] DivisionField.field DivisionField.number
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}
    {Z : C.Framed B ρ C' 1 one_ne_zero} {N : ℕ} {hN : N ≠ 0}
    (F : Z.DivisionField N hN)

namespace DivisionField

lemma uniform (z : TorusSpace E) :
    (F.X.fibre F.hJ).point z ≫ (Z.upstairs F.f N).left = (C.e z).left := by
  change (atGeneric Z.X.u.expMap z ≫ F.P.π.left) ≫ _ = _
  rw [upstairs,(Z.extended_chart F.f N).choose_spec.2,Category.assoc,
    ← Category.assoc F.P.π.left,F.P.fac,← Category.assoc]
  exact Z.uniform z

lemma uniform' (z : TorusSpace (Fibre E ρ)) :
    (F.Y.fibre F.hJ).point z ≫ (Z.upstairs F.f N).left = (C'.e z).left := by
  change (atGeneric Z.Y.u.expMap z ≫ F.Q.π.left) ≫ _ = _
  rw [upstairs,(Z.extended_chart F.f N).choose_spec.2,Category.assoc,
    ← Category.assoc F.Q.π.left,F.Q.fac,← Category.assoc]
  exact Z.uniform' z

set_option maxHeartbeats 2100000 in
def build (h : Z.Adjoint) : C.Framed B ρ C' N hN where
  D := F.upper
  X := F.X.model F.hJ
  Y := F.Y.model F.hJ
  b := F.X.fibre F.hJ
  b' := F.Y.fibre F.hJ
  fields := F.fields
  lattice := Z.lattice
  lattice' := Z.lattice'
  j := Z.j
  V := F.X.localFrame F.hJ
  V' := F.Y.localFrame F.hJ
  rigid := F.X.normalized F.hJ
  rigid' := F.Y.normalized F.hJ
  κ := F.f.comp Z.κ
  p := Z.upstairs F.f N
  change := (Z.extended_chart F.f N).choose_spec.1
  symmetric := Z.upper_symmetric F.f N
  power := Z.upper_power F.f N
  uniform := F.uniform
  uniform' := F.uniform'
  action := Z.upperAction F.f N
  act := by
    let _ : ModuleObj (𝓞 E) Z.D.A := Z.action
    exact F.P.action Z.act
  act' := by
    let _ : ModuleObj (𝓞 (Fibre E ρ)) Z.D.A := Z.action
    exact F.Q.action Z.act'
  rosati := Z.upper_adjoint F.f N h
  point := F.reads

theorem extension (h : Z.Adjoint) : Z.Extension (F.build h) := by
  refine ⟨specMap F.f,Z.extended_chart_base F.f,?_,?_⟩
  · exact ⟨𝟙 _,Category.comp_id _,(Category.id_comp _).trans F.left.symm⟩
  · exact ⟨𝟙 _,Category.comp_id _,(Category.id_comp _).trans F.right.symm⟩

end DivisionField
end IntegralSection.Chart.Framed
end Colmez.Vacuum
