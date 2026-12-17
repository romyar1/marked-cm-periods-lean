import ColmezArithmetic.SeparationWeilOrdinary
import ColmezArithmetic.SeparationWeilPoincareFrames
import ColmezArithmetic.StageRigidOpen

/-!
# The principal line and its global zero chart from an ordinary polarization

The initial neighbourhood is on the original line, over the ring of
integers. The trace-one construction uses this same index on each of
the four factors. In particular it contains the integral origin at
every place, independently of the marked complex embedding.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry CommRingCat Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Poincare
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

section
variable {J : Type} (N : LineBundle B.C.A.left J)
    (basis : Module.Basis Unit (𝓞 B.L) ((s.thetaLine M B (associated N)).H0 (𝓞 B.L))) (k : J)

abbrev InitialPolarization :=
  @Poincare.Initial s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    W _ _ _ _ B.C σ₀ B.isogeny.action _ _ (B.exponential h σ₀) _ (Equiv.refl _)
    (s.markedAxes M B) _ (s.direction_ne M B g σ₀) _ N basis k

variable {s M B g σ₀ h N basis k}

set_option maxHeartbeats 1400000 in
theorem InitialPolarization.poincare (Q : s.InitialPolarization M B g σ₀ h N basis k) :
    s.PoincareMarking M B g σ₀ h (associated N) basis (squareIndex k) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact Poincare.Initial.marking Q
end

set_option maxHeartbeats 1900000 in
structure PolarizedFrames where
  marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y
  I : Type
  N : LineBundle B.C.A.left I
  basis : Module.Basis Unit (𝓞 B.L) ((s.thetaLine M B (associated N)).H0 (𝓞 B.L))
  k : I
  initial : s.InitialPolarization M B g σ₀ h N basis k
  division : ∀ ρ, s.DivisionMarking M B g σ₀ h ρ
  degree :
    let V := InitialPolarization.poincare initial
    let pol := PoincareMarking.polarization_at V
    let R := OriginMarking.signed (PoincareMarking.initial V) marked pol;
    -Arch.mean (fun σ =>
      (((division (liftEmbedding σ₀ σ)).tateMarking R marked).canonicalTransport R marked pol).normLog) =
      -(B.C.height / 2 + B.n / 4 * log (2 * π))

variable {s M B g σ₀ h} (V : s.PolarizedFrames M B g σ₀ h)

set_option maxHeartbeats 1600000 in
def PolarizedFrames.poincare : s.PoincareFrames M B g σ₀ h where
  marked := V.marked
  I := (V.I × V.I) × (V.I × V.I)
  P := associated V.N
  basis := V.basis
  k := squareIndex V.k
  initial := InitialPolarization.poincare V.initial
  division := V.division
  degree := V.degree

def PolarizedFrames.principal : s.PrincipalFrames M B g σ₀ h := V.poincare.principal

set_option maxHeartbeats 1500000 in
theorem PolarizedFrames.rigid : V.principal.RigidOpen := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact Poincare.Initial.rigid (E := s.L) V.initial

end Colmez.ChosenBottom.Stage
