import ColmezArithmetic.StageGauges
import ColmezArithmetic.SeparationAuxSum
import ColmezArithmetic.OrdinaryColumns

/-!
# The simultaneous construction with actual theta kernels

Specify the archimedean expansion in one complex fibre. On each
ordinary chart give smooth sections and multiplicative frame
comparisons. At the terminal prime use the direct family before
restriction and the three gauges on the source.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix Module
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

structure Characters where
  𝔪 : Modulus s.L
  ideal : 𝔪.ideal = Ideal.span {(s.branch hx l hc).aux}
  u : Auxiliary 𝔪 (m x)
  order : ∀ w ∈ 𝔪.places, orderOf (u.ψ w) = auxOrder (discr a.F).natAbs a.Q x

def characters : s.Characters hx l hc := by
  let h := s.auxiliary l (s.branch hx l hc).aux_norm
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose, h.choose_spec.2.choose_spec⟩

variable [IsGalois ℚ K] [WeilData s.L] (d : s.LevelsData l)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (D₀ : Budget a)

set_option maxHeartbeats 700000 in
structure KernelImages where
  [normal : IsGalois ℚ B.L]
  σ₀ : B.L →+* ℂ
  r : ℕ
  y : Fin r → s.Points → s.Output hx → B.L
  independent : LinearIndependent ℂ (fun i p => σ₀ ∘ y i p)
  rank : s.fractionKept l * s.dimension hx l d ≤ (r : ℝ)
  upper : r ≤ finrank ℂ (s.sourceSpace hx l d)
  vacuum : (B.L →+* ℂ) → ℝ
  mean : s.ControlledMean M B vacuum
  scalars : ℕ → ℂ
  transport : s.Transports M B g vacuum σ₀ scalars
  formula : ∀ i, Nonempty (s.Formula hx l d (s.branch hx l hc) (s.characters hx l hc).u
    M B g y σ₀ scalars i)
  finite : ∀ P : Finset s.Points, Fintype.card (↥P) ≤ r →
    s.SmoothRepresentatives M B l D₀ (s.tensor hx P) (evaluationMatrix y P) σ₀
  terminal : ∀ P : Finset s.Points, Fintype.card (↥P) ≤ r →
    Nonempty (s.SourceGauges hx l hc d M B (conjugateAt σ₀) (tensorGram B.L (s.tensor hx P))
      (evaluationMatrix y P))

set_option maxHeartbeats 700000 in
def kernel_images (A : CMModel (ω.comp j) S) (w : s.KernelImages hx l hc d M B g D₀) :
    s.Images hx l d (s.branch hx l hc) M B g A D₀ := by
  let := w.normal
  exact {
    σ₀ := w.σ₀
    r := w.r
    y := w.y
    independent := w.independent
    rank := w.rank
    upper := w.upper
    vacuum := w.vacuum
    mean := w.mean
    arch := fun σ i => s.classSum_of_formula hx l d (s.branch hx l hc) (s.characters hx l hc).u
      M B g A D₀ w.vacuum w.y w.σ₀ w.scalars w.transport (w.formula i).some σ
    finite := fun P h => s.localRepresentatives_of_smooth M B l D₀ _ _ _ (w.finite P h)
    direct := fun P h => ⟨s.direct_of_gauges hx l hc d M B _ _ _ (w.terminal P h).some⟩ }

end Colmez.ChosenBottom.Stage
