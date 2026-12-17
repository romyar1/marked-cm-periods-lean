import ColmezArithmetic.StageBaseOrigin
import ColmezArithmetic.StageBaseDivision

/-!
# Pullback of the transported frames and their division-point laws
-/
noncomputable section
open New New.Arakelov New.Space NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection
variable {E K T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} {s : a.Stage x}
    {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {h : B.Eigenchart}
    [Field T] [NumberField T] (κ : B.L →ₐ[ℚ] T) (σ : T →+* ℂ)
    (P : s.PrincipalFrames M B g (σ.comp κ.toRingHom) h)

local notation "A₁" => B.extend κ
local notation "g₁" => B.extendFock κ g
local notation "h₁" => B.extend_eigen κ h

variable (ρ : ℂ ≃+* ℂ)

local notation "τ₁" => RingHom.comp (ρ : ℂ →+* ℂ) σ

set_option maxHeartbeats 2000000 in
def movedOver : s.TransportedFrame M A₁ g₁ σ h₁ (P.sectionOver κ σ) P.k ρ (P.transport ρ).T := by
  let : Algebra B.L T := κ.toAlgebra
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let : ModuleObj (𝓞 s.L) (B.C.extend T).A := (A₁).isogeny.action
  let := (P.transport ρ).T.weil s.units_for_tate
  exact @SignedFrame.extend (Fibre s.L ρ) (inferInstance : Field (Fibre s.L ρ))
    (inferInstance : CMType (Fibre s.L ρ)) ((P.transport ρ).T.weil s.units_for_tate)
    B.L T _ _ _ _ κ.toAlgebra B.n B.C (ofBasis P.line P.basis) τ₁ B.isogeny.action
    (A₁).isogeny.action _ _ _ _ (B.exponential h ((τ₁).comp κ.toRingHom))
    ((A₁).exponential h₁ τ₁) _ _ _ _ _ _ (P.transport ρ).frame (P.basisOver κ σ)
    (B.extend_exp_lattice κ h τ₁) (B.extend_exp_point κ h τ₁)

set_option maxHeartbeats 2000000 in
def transportOver : s.LineTransport M A₁ g₁ σ h₁ (P.originOver κ σ) ρ where
  T := (P.transport ρ).T
  p := (P.transport ρ).p
  norm := (P.transport ρ).norm
  minimal := (P.transport ρ).minimal
  frame := P.movedOver κ σ ρ
  division := by
    let : Algebra B.L T := κ.toAlgebra
    let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    let : ModuleObj (𝓞 s.L) (B.C.extend T).A := (A₁).isogeny.action
    let : ModuleObj (𝓞 s.L) (A₁).C.A := (A₁).isogeny.action
    let := (P.transport ρ).T.weil s.units_for_tate
    exact @Chart.extend_division s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
      W B.L T _ _ _ _ κ.toAlgebra B.n B.C (ofBasis P.line P.basis) (P.sectionOver κ σ)
      σ ρ ((P.transport ρ).T.weil s.units_for_tate)
      P.R.chart (P.transport ρ).frame.chart (P.transport ρ).division
      (P.originOver κ σ).chart (P.movedOver κ σ ρ).chart
      (fun z => B.extend_exp_point κ h σ
        (Axis.linear (Equiv.refl _) (s.markedAxes M B) (B.C.regular (σ.comp κ.toRingHom))
          (s.direction_ne M B g (σ.comp κ.toRingHom)) z))
      (fun z => B.extend_exp_point κ h τ₁
        (Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular ((τ₁).comp κ.toRingHom))
          (s.direction_ne M B g ((τ₁).comp κ.toRingHom)) z))

set_option maxHeartbeats 2000000 in
theorem transportOver_value : (P.transportOver κ σ ρ).value = (P.transport ρ).value := by
  let : Algebra B.L T := κ.toAlgebra
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let : ModuleObj (𝓞 s.L) (B.C.extend T).A := (A₁).isogeny.action
  let := (P.transport ρ).T.weil s.units_for_tate
  exact @SignedFrame.extend_coefficient (Fibre s.L ρ) (inferInstance : Field (Fibre s.L ρ))
    (inferInstance : CMType (Fibre s.L ρ)) ((P.transport ρ).T.weil s.units_for_tate)
    B.L T _ _ _ _ κ.toAlgebra B.n B.C (ofBasis P.line P.basis) τ₁ B.isogeny.action
    (A₁).isogeny.action _ _ _ _ (B.exponential h ((τ₁).comp κ.toRingHom))
    ((A₁).exponential h₁ τ₁) _ _ _ _ _ _ (P.transport ρ).frame
    (P.basisOver κ σ) (B.extend_exp_lattice κ h τ₁) (B.extend_exp_point κ h τ₁)
    (P.basis_over κ σ).choose_spec

end Colmez.ChosenBottom.Stage.PrincipalFrames
