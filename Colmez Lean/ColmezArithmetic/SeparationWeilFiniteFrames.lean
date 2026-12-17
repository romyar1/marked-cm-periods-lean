import ColmezArithmetic.SeparationWeilFinite
import ColmezArithmetic.SeparationWeilPolarizedFrames

/-!
# A marked integral model using only division points

At the chosen embedding the period test is replaced by torsion of one
point for each positive integer. The remaining finite values specify the
polarization on its integral multiples. At the other embeddings it is
enough to compare the marked generators under conjugation.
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
variable {J : Type} (N : LineBundle B.C.A.left J) (k : J)

abbrev FinitePolarization :=
  @Poincare.FiniteMarking s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    W _ _ _ _ B.C σ₀ B.isogeny.action _ _ (B.exponential h σ₀) _ (Equiv.refl _)
    (s.markedAxes M B) _ (s.direction_ne M B g σ₀) _ N k

variable {s M B g σ₀ h N k}

set_option maxHeartbeats 1500000 in
theorem FinitePolarization.initial (Q : s.FinitePolarization M B g σ₀ h N k)
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (basis : Module.Basis Unit (𝓞 B.L) ((s.thetaLine M B (associated N)).H0 (𝓞 B.L))) :
    s.InitialPolarization M B g σ₀ h N basis k := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact Poincare.FiniteMarking.initial Q (origin_axis marked) basis
end

set_option maxHeartbeats 1900000 in
structure FiniteFrames where
  marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y
  I : Type
  N : LineBundle B.C.A.left I
  basis : Module.Basis Unit (𝓞 B.L) ((s.thetaLine M B (associated N)).H0 (𝓞 B.L))
  k : I
  finite : s.FinitePolarization M B g σ₀ h N k
  division : ∀ ρ, s.DivisionMarking M B g σ₀ h ρ
  degree :
    let V := InitialPolarization.poincare (FinitePolarization.initial finite marked basis)
    let pol := PoincareMarking.polarization_at V
    let R := OriginMarking.signed (PoincareMarking.initial V) marked pol;
    -Arch.mean (fun σ =>
      (((division (liftEmbedding σ₀ σ)).tateMarking R marked).canonicalTransport R marked pol).normLog) =
      -(B.C.height / 2 + B.n / 4 * log (2 * π))

variable {s M B g σ₀ h} (V : s.FiniteFrames M B g σ₀ h)

set_option maxHeartbeats 1600000 in
def FiniteFrames.polarized : s.PolarizedFrames M B g σ₀ h where
  marked := V.marked
  I := V.I
  N := V.N
  basis := V.basis
  k := V.k
  initial := FinitePolarization.initial V.finite V.marked V.basis
  division := V.division
  degree := V.degree

def FiniteFrames.principal : s.PrincipalFrames M B g σ₀ h := V.polarized.principal

theorem FiniteFrames.rigid : V.principal.RigidOpen := V.polarized.rigid

end Colmez.ChosenBottom.Stage
