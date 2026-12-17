import ColmezArithmetic.SeparationWeilPolarized
import ColmezArithmetic.SeparationWeilAlgebraicFrames

/-!
# Principalized frames from the Poincaré line

The integral line is the trace-one diagonal pullback, with its primitive
section given by a basis of the direct image. Its pairing and signed
characteristic are not separate Picard hypotheses.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry CommRingCat Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

set_option maxHeartbeats 1800000 in
structure PoincareFrames where
  marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y
  I : Type
  P : LineBundle (B.C.A ⊗ B.C.A).left I
  basis : Module.Basis Unit (𝓞 B.L) ((s.thetaLine M B P).H0 (𝓞 B.L))
  k : I
  initial : s.PoincareMarking M B g σ₀ h P basis k
  division : ∀ ρ, s.DivisionMarking M B g σ₀ h ρ
  degree :
    let pol := PoincareMarking.polarization_at initial
    let R := OriginMarking.signed (PoincareMarking.initial initial) marked pol;
    -Arch.mean (fun σ =>
      (((division (liftEmbedding σ₀ σ)).tateMarking R marked).canonicalTransport R marked pol).normLog) =
      -(B.C.height / 2 + B.n / 4 * log (2 * π))

variable {s M B g σ₀ h}

set_option maxHeartbeats 1600000 in
def PoincareFrames.algebraic (V : s.PoincareFrames M B g σ₀ h) :
    s.AlgebraicFrames M B g σ₀ h where
  marked := V.marked
  I := V.I
  line := s.thetaLine M B V.P
  basis := V.basis
  polarized := PoincareMarking.polarization_at V.initial
  k := V.k
  origin := PoincareMarking.initial V.initial
  division := V.division
  degree := V.degree

def PoincareFrames.principal (V : s.PoincareFrames M B g σ₀ h) :
    s.PrincipalFrames M B g σ₀ h := V.algebraic.principal

end Colmez.ChosenBottom.Stage
