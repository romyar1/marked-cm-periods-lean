import ColmezArithmetic.GoodUnifiedColumns
import ColmezArithmetic.SeparationLiftDescent

/-!
# Nonterminal geometry over the field of definition

Each ordered family of sections is expanded in the original smooth
coordinates. The terminal gauges and archimedean base change are kept
unchanged. The unscaled frame supplies both local estimates at a good
prime and supplies the fixed-prime estimate on the other branch.
-/

noncomputable section
open New NumberField SharedLean.CM Matrix Module
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (P : AbsolutePeriod) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (U : Finset a.F)
    (σ₀ : B.L →+* ℂ) (z : ℂ) (F : IntermediateField ℚ ℂ)

attribute [local instance] Enlarged.normal

variable {r : ℕ} (w : s.Enlarged M P B g U σ₀ z F)
    (y : Fin r → s.Points → s.Output hx → F)

set_option maxHeartbeats 800000 in
def UnscaledLocalGeometry : Prop :=
  ∀ Q : Finset s.Points, Fintype.card (↥Q) ≤ r →
    let V := evaluationMatrix (w.values s hx M P B g U σ₀ z F y) Q
    s.UnscaledRepresentatives M w.model l D₀ (s.tensor hx Q) V w.σ ∧
    Nonempty (s.SourceGauges hx l hc (s.levels hx l hc) M w.model (conjugateAt w.σ)
      (tensorGram w.model.L (s.tensor hx Q)) V)

/-- Geometric input on each family of values over a specified coefficient
field, with the original theta displacements at the finite primes. -/
def UnscaledGeometryOver (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) : Prop :=
  ∀ (r : ℕ) (φ : Fin r → s.Source hx l hc),
    (∀ i, φ i ∈ s.traceSource hx l hc u ∧ Short.IsShort s.rawShort (φ i).val) →
    LinearIndependent ℂ (fun i => C (φ i)) →
    ∀ (F : IntermediateField ℚ ℂ), NumberField F → IsGalois ℚ F →
      galoisClosureC s.L ≤ F → galoisClosureC B.L ≤ F →
      (∀ i p k, (φ i).val.val p k ∈ F) →
      ∀ y : Fin r → s.Points → s.Output hx → F, (∀ i p k, (y i p k : ℂ) = C (φ i) p k) →
      ∃ w : s.Enlarged M P B g U σ₀ z F,
        s.UnscaledLocalGeometry hx l hc M P D₀ B g U σ₀ z F w y

set_option maxHeartbeats 800000 in
theorem localGeometry_of_unscaled (h : s.UnscaledLocalGeometry hx l hc M P D₀ B g U σ₀ z F w y) :
    s.LocalGeometry hx l hc M P D₀ B g U σ₀ z F w y := by
  intro Q hQ
  exact ⟨s.cartierRepresentatives_of_unscaled M w.model l D₀ _ _ _ (h Q hQ).1,(h Q hQ).2⟩

set_option maxHeartbeats 800000 in
theorem geometryOver_of_unscaled {C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx}
    (h : s.UnscaledGeometryOver hx l hc M P D₀ B g u U σ₀ z C) :
    s.GeometryOver hx l hc M P D₀ B g u U σ₀ z C := by
  intro d φ hφ hi L hL hG h₁ h₂ h₃ Y hY
  obtain ⟨w',hw⟩ := h d φ hφ hi L hL hG h₁ h₂ h₃ Y hY
  exact ⟨w',s.localGeometry_of_unscaled hx l hc M P D₀ B g U σ₀ z L w' Y hw⟩

end Colmez.ChosenBottom.Stage
