import ColmezArithmetic.StageShort
import ColmezArithmetic.StageLower
import ColmezArithmetic.ShortGauges
import ColmezArithmetic.RankImage

/-!
# Rank and short columns for the marked stage

On the simultaneous kernel of the residue traces, compare the
weighted principal row with the upper map. Its source carries the
actual finite and archimedean gauges. A kernel estimate for the
Bessel map and the common-scalar identity suffice.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Module Finset
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

abbrev outputSpace := s.Points → s.Output hx → ℂ

def shortGauge : TraceKernel.Gauges (s.Source hx l hc) (ℂ ≃+* ℂ) :=
  Short.gauges ((s.levels hx l hc).L 0) (s.diagram hx).input ((s.diagram hx).sourceTwist 0)

theorem gauge_span :
    Submodule.span ℂ ((s.shortGauge hx l hc).short s.initialBound) = ⊤ := by
  have he : (s.shortGauge hx l hc).short s.initialBound =
      {φ : s.Source hx l hc | Short.IsShort s.initialBound φ.val} := by
    ext φ
    exact Short.short_iff (K := (s.levels hx l hc).L 0) (κ := (s.diagram hx).input)
      (e := (s.diagram hx).sourceTwist 0) φ _
  rw [he]
  exact s.short_span hx l hc

def FixedBound {V : Type} [AddCommGroup V] [Module ℂ V] (n : ℕ) (T : Module.End ℂ V) :=
  n * finrank ℂ (LinearMap.ker (1 - T)) ≤ finrank ℂ V

set_option maxHeartbeats 600000 in
structure ScalarAction where
  U : FinPlace s.L → Module.End ℂ (s.Source hx l hc)
  places : Finset (FinPlace s.L)
  count : places.card = s.f
  order : ∀ w, U w ^ (l.N - 1) = 1
  commute : ∀ w v, Commute (U w) (U v)
  fixed : ∀ w ∈ places, FixedBound (V := s.Source hx l hc) (l.N - 1) (U w)
  translation : ∀ w, ∃ y ∈ stdLevel s.L (Rows x 0), ∀ φ,
    (U w φ).val = algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) y φ.val

variable (u : s.ScalarAction hx l hc)

abbrev traceSource := TraceKernel.source (K := ℂ) (V := s.Source hx l hc) (l.N - 1) u.U u.places

theorem gauge_preserved (w : FinPlace s.L) : (s.shortGauge hx l hc).preserves (u.U w) := by
  obtain ⟨y, hy, h⟩ := u.translation w
  exact Short.preserves (K := (s.levels hx l hc).L 0) (κ := (s.diagram hx).input)
    (e := (s.diagram hx).sourceTwist 0) hy (u.U w) h

variable [WeilData s.L]

abbrev triangle (Y : s.Lower) := RankChain.marked Y (o a.Q x) (R x ^ 8)

structure Comparison (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) where
  Y : s.Lower
  compact : (Y (m x)).IsStd
  P : s.Source hx l hc →ₗ[ℂ] (s.triangle Y).level (s.characters hx l hc).𝔪 0
  loss : (finrank ℂ (LinearMap.ker P) : ℝ) ≤ ((b a.Q x : ℝ)⁻¹) ^ 12 * finrank ℂ (s.Source hx l hc)
  e : (s.triangle Y).Forms 0 (m x) →ₗ[ℂ] s.outputSpace hx
  faithful : Function.Injective e
  scalar : ℂ
  identity : ∀ φ ∈ s.traceSource hx l hc u,
    e ((s.triangle Y).principalChain (s.characters hx l hc).u (o a.Q x) (R x ^ 8) (P φ)) =
      scalar • C φ

end Colmez.ChosenBottom.Stage
