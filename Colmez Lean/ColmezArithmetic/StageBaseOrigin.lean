import ColmezArithmetic.StageBaseSigned
import ColmezArithmetic.StageBasePoints
import ColmezArithmetic.StageBaseBasis
import ColmezArithmetic.StageBaseDirections
import ColmezArithmetic.StageBasePolarization

/-!
# The original rigidified reading after coefficient extension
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

abbrev lineOver : LineBundle (A₁).C.A.left P.I :=
  letI : Algebra B.L T := κ.toAlgebra
  B.C.extendLine T P.line

def basisOver : Module.Basis Unit (𝓞 (A₁).L) ((P.lineOver κ σ).H0 (𝓞 (A₁).L)) :=
  (P.basis_over κ σ).choose

abbrev sectionOver : IntegralSection (A₁).C.A :=
  ofBasis (P.lineOver κ σ) (P.basisOver κ σ)

set_option maxHeartbeats 1800000 in
def originOver : s.OriginFrame M A₁ g₁ σ h₁ (P.sectionOver κ σ) P.k := by
  let : Algebra B.L T := κ.toAlgebra
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let : ModuleObj (𝓞 s.L) (B.C.extend T).A := (A₁).isogeny.action
  exact @SignedFrame.extend s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    W B.L T _ _ _ _ κ.toAlgebra B.n B.C (ofBasis P.line P.basis) σ B.isogeny.action
    (A₁).isogeny.action _ _ _ _ (B.exponential h (σ.comp κ.toRingHom))
    ((A₁).exponential h₁ σ) _ _ _ _ _ _ P.R (P.basisOver κ σ)
    (B.extend_exp_lattice κ h σ) (B.extend_exp_point κ h σ)

set_option maxHeartbeats 1600000 in
theorem originOver_value : (P.originOver κ σ).value = P.R.value := by
  let : Algebra B.L T := κ.toAlgebra
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let : ModuleObj (𝓞 s.L) (B.C.extend T).A := (A₁).isogeny.action
  exact @SignedFrame.extend_coefficient s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    W B.L T _ _ _ _ κ.toAlgebra B.n B.C (ofBasis P.line P.basis) σ B.isogeny.action
    (A₁).isogeny.action _ _ _ _ (B.exponential h (σ.comp κ.toRingHom))
    ((A₁).exponential h₁ σ) _ _ _ _ _ _ P.R (P.basisOver κ σ)
    (B.extend_exp_lattice κ h σ) (B.extend_exp_point κ h σ) (P.basis_over κ σ).choose_spec

set_option maxHeartbeats 1200000 in
theorem polarizedOver :
    letI := (A₁).isogeny.action
    (P.sectionOver κ σ).Polarized (B := (A₁).C) σ s.L := by
  let : Algebra B.L T := κ.toAlgebra
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let : ModuleObj (𝓞 s.L) (B.C.extend T).A := (A₁).isogeny.action
  exact @extend_polarized s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    B.L T _ _ _ _ κ.toAlgebra B.n B.C (ofBasis P.line P.basis)
    B.isogeny.action (A₁).isogeny.action (P.basisOver κ σ) (σ.comp κ.toRingHom) P.polarized
    (New.Variety.isGroupBaseChange_counit (O := 𝓞 s.L) (A := B.C.A) (intBase B.L T)) σ

end Colmez.ChosenBottom.Stage.PrincipalFrames
