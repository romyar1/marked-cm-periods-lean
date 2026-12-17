import ColmezArithmetic.SeparationExpansionOne

/-!
# A framed family with one level-one pullback

The period axes are specified on the original charts. The section
on the [2] pullback determines the higher level readings in both
fibres with the same normalization.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} (B : HodgeChart L n)
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (i : InfinitePlace E → Fin n) (s t : InfinitePlace E → ℂ)

attribute [local instance] Framed.action

def FramedLaw : Prop :=
  C.PeriodChart B (Equiv.refl _) i s ∧ C'.PeriodChart B (places E ρ).symm i t ∧
  ∃ Z : ∀ (N : ℕ) (hN : N ≠ 0), C.Framed B ρ C' N hN,
    (∃ q, (Z 1 one_ne_zero).Reads q) ∧
    ∀ N hN, (Z 1 one_ne_zero).Extension (Z N hN)

set_option maxHeartbeats 1600000 in
theorem polarized_of_framed (h : C.FramedLaw B ρ C' i s t) :
    C.PolarizedLaw B ρ C' i s t := by
  obtain ⟨h₀,h₁,Z,⟨q,hq⟩,he⟩ := h
  choose r hr using fun N hN => (he N hN).reads hq
  refine ⟨fun N hN => (Z N hN).level h₀ h₁ (r N hN) (hr N hN),fun N hN => ?_⟩
  let W := Z N hN
  exact ⟨⟨W.symmetric,W.power,W.uniform,W.uniform'⟩,⟨W.action,fun _ => rfl,W.rosati⟩,he N hN⟩

end IntegralSection.Chart
end Colmez.Vacuum
