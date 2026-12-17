import ColmezArithmetic.SeparationWeilMarkedFrame
import ColmezArithmetic.SeparationWeilMarked

/-!
# Algebraic initial data on the marked stage

The initial marking consists of its period lattice, a chart at zero,
the trace-one graph identity in the Picard group and the finite Weil
pairings. It contains no holomorphic function or section coefficient.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

abbrev OriginMarking (H : IntegralSection B.C.A) (k : H.I) :=
  @IntegralSection.MarkedLine s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    W _ _ _ _ B.C σ₀ B.isogeny.action _ _ (B.exponential h σ₀) _ (Equiv.refl _)
    (s.markedAxes M B) _ (s.direction_ne M B g σ₀) H k

variable {s M B g σ₀ h} {H : IntegralSection B.C.A} {k : H.I}
set_option maxHeartbeats 1400000 in
def OriginMarking.signed (R : s.OriginMarking M B g σ₀ h H k)
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (pol : let _ := B.isogeny.action
           H.Polarized (B := B.C) σ₀ s.L) : s.OriginFrame M B g σ₀ h H k := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact MarkedLine.signed R (origin_axis marked) (polarized_integral (B := B.C) H σ₀ (E := s.L) pol).1

end Colmez.ChosenBottom.Stage
