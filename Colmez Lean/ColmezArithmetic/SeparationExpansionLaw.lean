import ColmezArithmetic.SeparationExpansionModel
import ColmezArithmetic.SeparationVacuumRosatiSquare

/-!
# Tangent criterion for geometric transport

The comparison uses no hypotheses about higher coefficients.
The common tangent at the origin, level-wise line isomorphisms,
rigidifications and the image of a single division generator at
each level suffice, together with one algebraic similitude square.
-/

noncomputable section
open New New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ)

namespace TangentAt
variable {C ρ C' s t}

def Square (a : Similitude E) (X : C.TangentAt ρ C' s t 1 one_ne_zero)
    (Y : C.TangentAt ρ C' s t a.b (by have := a.large; omega)) : Prop :=
  ∃ f : Y.D.A.left ⟶ X.D.A.left,
    Y.D.L.picClass = X.D.L.picClass.pull f ∧
    X.b.Realizes Y.b f a.a ∧ X.b'.Realizes Y.b' f a.a

theorem square_of_rosati (a : Similitude E) (X : C.TangentAt ρ C' s t 1 one_ne_zero)
    (Y : C.TangentAt ρ C' s t a.b (by have := a.large; omega)) [ModuleObj (𝓞 E) Y.D.A]
    (m : Y.D.A.left ⟶ X.D.A.left)
    (c : Pic Y.D.A.left) (hc : c.ParallelogramLaw)
    (h₁ : X.D.L.picClass.pull m = c.pull ((2 : ℕ) • 𝟙 Y.D.A).left)
    (h₂ : Y.D.L.picClass = c.pull ((2 * a.b) • 𝟙 Y.D.A).left)
    (hr : ∀ x y : Y.D.A ⟶ Y.D.A, c.pairing (a.a • x) y = c.pairing x (star a.a • y))
    (hu : X.b.Realizes Y.b ((a.a • 𝟙 Y.D.A).left ≫ m) a.a)
    (hv : X.b'.Realizes Y.b' ((a.a • 𝟙 Y.D.A).left ≫ m) a.a) :
    Square a X Y := by
  refine ⟨_,?_,hu,hv⟩
  rw [Pic.pull_comp,h₁,h₂,rosati_pull a hc hr]

end TangentAt

def TangentLaw : Prop :=
  ∃ (Z : ∀ (N : ℕ) (hN : N ≠ 0), C.TangentAt ρ C' s t N hN) (a : Similitude E),
    (∀ N hN, (Z 1 one_ne_zero).Power (Z N hN)) ∧
    TangentAt.Square a (Z 1 one_ne_zero) (Z a.b (by have := a.large; omega))

set_option maxHeartbeats 1000000 in
theorem geometric_of_tangent (h : C.TangentLaw ρ C' s t) : C.GeometricLaw ρ C' s t := by
  obtain ⟨Z,a,hpower,hsq⟩ := h
  let X := Z 1 one_ne_zero
  obtain ⟨F,hF⟩ := X.V.root_exists (Equiv.refl _) s X.rigid
  obtain ⟨G,hG⟩ := X.V'.root_exists (places E ρ).symm t X.rigid'
  exact ⟨F,G,a,fun N hN => X.reading (Z N hN) hF hG (hpower N hN),hF.1,hG.1,hsq⟩

end IntegralSection.Chart
end Colmez.Vacuum
