import ColmezArithmetic.SeparationWeilDiagonal
import ColmezArithmetic.SeparationWeilAlgebraic

/-!
# The normalized Poincaré line at the marked stage

Use precisely the CM action of the model, the trace-one scalar of the
marked Weil datum, and the original choice of exponential.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Poincare Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)
    {J : Type} (P : LineBundle (B.C.A ⊗ B.C.A).left J)

abbrev thetaLine :=
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  diagonalLine P (characteristic s.L)

variable (basis : Module.Basis Unit (𝓞 B.L) ((s.thetaLine M B P).H0 (𝓞 B.L))) (k : J)

abbrev PoincareMarking :=
  @Poincare.Marking s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    W _ _ _ _ B.C σ₀ B.isogeny.action _ _ (B.exponential h σ₀) _ (Equiv.refl _)
    (s.markedAxes M B) _ (s.direction_ne M B g σ₀) _ P basis k

variable {s M B g σ₀ h P basis k}
set_option maxHeartbeats 1500000 in
theorem PoincareMarking.initial (Q : s.PoincareMarking M B g σ₀ h P basis k) :
    s.OriginMarking M B g σ₀ h (ofBasis (s.thetaLine M B P) basis) k := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact Poincare.Marking.origin Q

set_option maxHeartbeats 1500000 in
theorem PoincareMarking.polarization_at (Q : s.PoincareMarking M B g σ₀ h P basis k) :
    let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    (ofBasis (s.thetaLine M B P) basis).Polarized (B := B.C) σ₀ s.L := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact Poincare.Marking.polarized (E := s.L) Q

end Colmez.ChosenBottom.Stage
