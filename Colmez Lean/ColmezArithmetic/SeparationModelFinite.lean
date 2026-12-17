import ColmezArithmetic.SeparationModelDescent
import ColmezArithmetic.SeparationModelTorsion
import Lib.Shimura.AbelianScheme.CMSeparableIsogeny
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Construction of the marked division field

The kernel ring for multiplication is finite over the original
field of definition. Its image at the generator gives a number
field, and the conjugate embedding gives the other fibre. Both
embeddings lift to the original valuative arcs. The short argument
for finiteness of multiplication is adapted from Axiom Math
c578e9b1, Apache 2.0, `Lib/Shimura/WeakNeron/TorsionDegree/FiniteKernel.lean`.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

private theorem finite_multiple {k : Type} [Field k] {A : Over (Spec (of k))}
    [IsAbelianScheme A] {n m : ℕ} (hd : SmoothOfRelativeDimension n A.hom) (hm : (m : k) ≠ 0) :
    AlgebraicGeometry.IsFinite (m • 𝟙 A).left := by
  let f := m • 𝟙 A
  have : FormallyUnramified f.left := formallyUnramified_nsmul_of_dimension hd hm
  have : IsProper f.left := inferInstance
  have : LocallyQuasiFinite f.left := by
    refine ⟨fun {U} hU {V} hV e => ?_⟩
    have := f.left.formallyUnramified_appLE hU hV e
    have := f.left.finiteType_appLE hU hV e
    algebraize [(f.left.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  exact AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite f.left

namespace IntegralSection.Chart.Framed
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}
    (Z : C.Framed B ρ C' 1 one_ne_zero)

set_option maxHeartbeats 1200000 in
theorem division_field (h : C.MarkedDivision ρ C') (N : ℕ) (hN : N ≠ 0) :
    Nonempty (Z.DivisionField N hN) := by
  have hd : SmoothOfRelativeDimension n Z.D.A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback Z.change.isPullback B.sm
  have hm : (((2*N)^2 : ℕ) : Z.D.k) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hf := finite_multiple hd hm
  obtain ⟨k,hk,hn,f,e,t,he,ht,hx⟩ :=
    descends_kernel _ hf (Z.generatorPoint hN) (Z.generator_killed hN)
  let e' := (ρ : ℂ →+* ℂ).comp e
  have he' : e'.comp f = Z.b'.embedding := by
    rw [Z.fields,← he]
    rfl
  obtain ⟨α,hα,hg,ha⟩ := Z.b.lift_base f e he
  obtain ⟨α',hα',hg',ha'⟩ := Z.b'.lift_base f e' he'
  refine ⟨⟨k,f,α,α',hα,hα',?_,t,ht,?_,?_⟩⟩
  · rw [hg,hg']
  · rw [← Category.assoc,ha,hx]
    rfl
  · rw [← Category.assoc,ha',Z.generator_conjugate h hN,← hx,← Category.assoc]
    exact congrArg (· ≫ t) (Spec.map_comp (ofHom e) (ofHom (ρ : ℂ →+* ℂ))).symm

end IntegralSection.Chart.Framed
end Colmez.Vacuum
