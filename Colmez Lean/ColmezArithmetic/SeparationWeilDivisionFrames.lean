import ColmezArithmetic.SeparationWeilPrincipal
import ColmezArithmetic.SeparationWeilMarked

/-!
# Principal frames from one signed frame and division points

Each division marking specifies one point per level. Both the full
period lattice and the signed analytic frame of the conjugate model
are consequences.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

set_option maxHeartbeats 1600000 in
structure DivisionFrames where
  marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y
  I : Type
  line : LineBundle B.C.A.left I
  basis : Module.Basis Unit (𝓞 B.L) (line.H0 (𝓞 B.L))
  polarized : let _ := B.isogeny.action
              (ofBasis line basis).Polarized (B := B.C) σ₀ s.L
  k : I
  R : s.OriginFrame M B g σ₀ h (ofBasis line basis) k
  division : ∀ ρ, s.DivisionMarking M B g σ₀ h ρ
  degree : -Arch.mean (fun σ =>
      (((division (liftEmbedding σ₀ σ)).tateMarking R marked).canonicalTransport R marked polarized).normLog) =
    -(B.C.height / 2 + B.n / 4 * log (2 * π))

variable {s M B g σ₀ h}

set_option maxHeartbeats 1450000 in
def DivisionFrames.principal (P : s.DivisionFrames M B g σ₀ h) :
    s.PrincipalFrames M B g σ₀ h where
  marked := P.marked
  I := P.I
  line := P.line
  basis := P.basis
  polarized := P.polarized
  k := P.k
  R := P.R
  transport ρ := ((P.division ρ).tateMarking P.R P.marked).canonicalTransport P.R P.marked P.polarized

theorem DivisionFrames.principal_degree (P : s.DivisionFrames M B g σ₀ h) : P.principal.Degree := P.degree

end Colmez.ChosenBottom.Stage
