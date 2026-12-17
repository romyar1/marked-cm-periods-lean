import ColmezArithmetic.StageGluing
import ColmezArithmetic.TerminalTheta

/-!
# Gluing for the theta kernels of the actual upper integral

All finite data and all trace-zero columns share the same scalar.
The norm bound follows from the archimedean scale estimates, without
a separate hypothesis on any of the edge characters.
-/
noncomputable section
open New New.Space New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)

variable {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (i : ∀ r, X r ⊕ Unit ≃ Rows x r) (g : ∀ r, Gf s.L (Rows x r))
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]


variable (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (f : B.Fock)
    (σ : B.L →+* ℂ) (d : ∀ r, (s.arrowSpace r).finitePart)

private theorem even_row {x : ℕ} (hx : 8 ≤ x) (r : ℕ) : 2 ∣ Fintype.card (Rows x r) := by
  refine ⟨k x / 2 + r * ((Scales.t x + 1) / 2),?_⟩
  rw [Fintype.card_fin, mul_add 2, (half_ranks hx).1, mul_left_comm 2 r, (half_ranks hx).2]

local notation "Kₜ" => s.upperKernels hx l (s.levels hx l hc) (s.branch hx l hc)
  (Characters.u (s.characters hx l hc)) M B f σ

set_option maxHeartbeats 900000 in
def thetaEdges : s.EdgeLifts hx l ι i g :=
  fun r => thetaLiftAt (i r) (i (r+1)) (g r) (g (r+1)) (Kₜ r) (d r) (weightPlaces s.L ι)

local notation "Lₜ" => s.thetaEdges hx l hc ι i g M B f σ d

set_option maxHeartbeats 1200000 in
theorem upper_covariant : s.Covariance hx l hc ι i g Lₜ := by
  intro r hr
  let μ := (s.characters hx l hc).u.μ (o a.Q x) (R x ^ 8) (r + 1)
  refine theta_covariant (i r) (i (r+1)) (g r) (g (r+1)) (Kₜ r) (d r) μ
    (even_row hx _) (even_row hx _) ?_
  rw [upperKernels,dite_eq_left hr]
  rfl

set_option maxHeartbeats 900000 in
theorem theta_glue {φ : s.Source hx l hc} (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc)) :
    s.gluedForms hx l hc ι i g Lₜ φ =
      s.gluingScalar hx l hc ι X • s.directForms hx l hc ι i g Lₜ φ :=
  s.stage_glue hx l hc ι i g Lₜ (s.upper_covariant hx l hc ι i g M B f σ d) hφ

set_option maxHeartbeats 1500000 in
theorem theta_common_scalar (ha : ArchSize a.Q x) :
    ∃ c : ℂ, ‖ι c‖ ≤ (l.N : ℝ) ^ (m x * s.f * b a.Q x) ∧
      ∀ (d : ∀ r, (s.arrowSpace r).finitePart) (φ : s.Source hx l hc),
        φ ∈ s.traceSource hx l hc (s.action hx l hc) →
        let L := s.thetaEdges hx l hc ι i g M B f σ d
        s.gluedForms hx l hc ι i g L φ = c • s.directForms hx l hc ι i g L φ :=
  ⟨_,s.gluingScalar_norm hx l hc ι i ha,fun d _ hφ => s.theta_glue hx l hc ι i g M B f σ d hφ⟩

end Colmez.ChosenBottom.Stage
