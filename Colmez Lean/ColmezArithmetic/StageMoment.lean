import ColmezArithmetic.StageComparison
import ColmezArithmetic.BesselMoment
import ColmezArithmetic.RankEndpoint

/-!
# The Bessel period in the same principal realization as the lower lifts

Require the unfolded pairings and the estimate on their translated
matrices. The rank of the Bessel period follows from these data.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Module
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (u : s.ScalarAction hx l hc) [WeilData s.L]
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) (ha : ArchSize a.Q x)

set_option maxHeartbeats 700000 in
structure PeriodComparison where
  Y : s.Lower
  compact : (Y (m x)).IsStd
  P : s.Source hx l hc →ₗ[ℂ] (s.triangle Y).level (s.characters hx l hc).𝔪 0
  moment : RankBessel.Moment (V := s.Source hx l hc)
    (H := (s.triangle Y).level (s.characters hx l hc).𝔪 0) P (b a.Q x)
  scalar : ℂ
  identity : ∀ φ ∈ s.traceSource hx l hc u,
    s.endpoint hx Y ha compact ((s.triangle Y).principalChain (s.characters hx l hc).u (o a.Q x) (R x ^ 8) (P φ)) =
      scalar • C φ

set_option maxHeartbeats 700000 in
def comparison_of_period (w : s.PeriodComparison hx l hc u C ha) : s.Comparison hx l hc u C where
  Y := w.Y
  compact := w.compact
  P := w.P
  loss := w.moment.loss
  e := s.endpoint hx w.Y ha w.compact
  faithful := s.endpoint_injective hx w.Y ha w.compact
  scalar := w.scalar
  identity := w.identity

end Colmez.ChosenBottom.Stage
