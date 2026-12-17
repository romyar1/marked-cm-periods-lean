import ColmezArithmetic.SeparationExpansionTransition

/-!
# Polarized power levels and the whole tower law

The same CM action reads the division generator and acts adjointly
to conjugation on the polarized line. The integral similitude is
constructed by the Cayley transform. All of the required squares
follow from the coefficient extensions and the fixed Hodge chart.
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

namespace Level
variable {B C ρ C' i s t} {N : ℕ} {hN : N ≠ 0}

def Polarized (W : C.Level B ρ C' i s t N hN) : Prop :=
  ∃ _ : ModuleObj (𝓞 E) W.D.A,
    (∀ a, W.m a = a • 𝟙 W.D.A) ∧
    ∀ (a : 𝓞 E) (x y : W.D.A ⟶ W.D.A),
      W.lineClass.pairing (a • x) y = W.lineClass.pairing x (star a • y)

set_option maxHeartbeats 1400000 in
theorem Extension.square (a : Similitude E)
    {Z : C.Level B ρ C' i s t 1 one_ne_zero}
    {W : C.Level B ρ C' i s t a.b (by have := a.large; omega)}
    (h : Z.Extension W) (hZ : Z.OverChart) (hW : W.OverChart) (hr : W.Polarized) :
    TangentAt.Square a Z.tangentAt W.tangentAt := by
  obtain ⟨action,hm,hstar⟩ := hr
  obtain ⟨p,hp,hu,hv⟩ := h.transition hZ hW
  have h₁ := hu.realizes W.act a.a
  have h₂ := hv.realizes W.act' a.a
  rw [hm] at h₁ h₂
  let _ : ModuleObj (𝓞 E) W.tangentAt.D.A := action
  exact TangentAt.square_of_rosati a Z.tangentAt W.tangentAt p W.lineClass
    hW.symmetric (hZ.base_line hW hp) hW.power (hstar a.a) h₁ h₂

end Level

def PolarizedLaw : Prop :=
  ∃ Z : ∀ (N : ℕ) (hN : N ≠ 0), C.Level B ρ C' i s t N hN,
    ∀ N hN, (Z N hN).OverChart ∧ (Z N hN).Polarized ∧ (Z 1 one_ne_zero).Extension (Z N hN)

set_option maxHeartbeats 1000000 in
theorem tower_of_polarized (h : C.PolarizedLaw B ρ C' i s t) : C.TowerLaw B ρ C' i s t := by
  obtain ⟨Z,hZ⟩ := h
  obtain ⟨a⟩ := similitude (E := E)
  have h₁ := (hZ 1 one_ne_zero).1
  refine ⟨Z,a,fun N hN => ?_,?_⟩
  · obtain ⟨hW,_,he⟩ := hZ N hN
    exact he.link h₁ hW
  · obtain ⟨hW,hr,he⟩ := hZ a.b (by have := a.large; omega)
    exact he.square a h₁ hW hr

end IntegralSection.Chart
end Colmez.Vacuum
