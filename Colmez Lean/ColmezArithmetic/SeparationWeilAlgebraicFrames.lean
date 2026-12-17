import ColmezArithmetic.SeparationWeilAlgebraic
import ColmezArithmetic.SeparationWeilDivisionFrames

/-!
# The marked arithmetic line suffices for all the analytic frames

With the direct-image degree evaluated using the canonical transports,
no separate analytic trivialization or coefficient has to be supplied.
The only periods specified are those at the original embedding.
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
structure AlgebraicFrames where
  marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y
  I : Type
  line : LineBundle B.C.A.left I
  basis : Module.Basis Unit (𝓞 B.L) (line.H0 (𝓞 B.L))
  polarized : let _ := B.isogeny.action
              (ofBasis line basis).Polarized (B := B.C) σ₀ s.L
  k : I
  origin : s.OriginMarking M B g σ₀ h (ofBasis line basis) k
  division : ∀ ρ, s.DivisionMarking M B g σ₀ h ρ
  degree :
    let R := OriginMarking.signed origin marked polarized;
    -Arch.mean (fun σ =>
      (((division (liftEmbedding σ₀ σ)).tateMarking R marked).canonicalTransport R marked polarized).normLog) =
      -(B.C.height / 2 + B.n / 4 * log (2 * π))

variable {s M B g σ₀ h}

set_option maxHeartbeats 1450000 in
def AlgebraicFrames.divisionFrames (P : s.AlgebraicFrames M B g σ₀ h) :
    s.DivisionFrames M B g σ₀ h where
  marked := P.marked
  I := P.I
  line := P.line
  basis := P.basis
  polarized := P.polarized
  k := P.k
  R := OriginMarking.signed P.origin P.marked P.polarized
  division := P.division
  degree := P.degree

def AlgebraicFrames.principal (P : s.AlgebraicFrames M B g σ₀ h) :
    s.PrincipalFrames M B g σ₀ h := P.divisionFrames.principal

end Colmez.ChosenBottom.Stage
