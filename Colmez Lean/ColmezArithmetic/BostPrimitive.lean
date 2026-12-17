import ColmezArithmetic.BostPrincipal
import ColmezArithmetic.StageRigidOpen
import ColmezArithmetic.SeparationRefineStage

/-!
# Primitive readings at every finite place of the marked stage
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {h : B.Eigenchart}
    (P : s.PrincipalFrames M B g σ₀ h)

set_option maxHeartbeats 1900000 in
theorem primitive_readings (hP : P.RigidOpen) :
    (∀ z, IsIntegral ℤ (vacuumAt s.L (P.coefficient σ₀) z)) ∧
      UnitReadings s.L (P.coefficient σ₀) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have pol := polarized_integral (B := B.C) (ofBasis P.line P.basis) σ₀ (E := s.L) P.polarized
  rw [P.origin]
  exact P.R.localFrame.primitive_basis P.covers P.R.automorphy hP pol.1 P.R.evaluates

end Colmez.ChosenBottom.Stage.PrincipalFrames
