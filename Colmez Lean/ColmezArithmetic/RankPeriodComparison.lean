import ColmezArithmetic.RankUnfold
import ColmezArithmetic.StageMoment

/-!
# Stage comparison from the two class expansions

The inputs are an odd initial grading, the class expansions of the
Poincaré series and the Bessel integral, the translated Petersson
coefficient bound, and the common-scalar seesaw identity. The source
map is the Riesz representative at the unnormalized covector.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Module
open scoped Classical InnerProductSpace
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L]

set_option maxHeartbeats 900000 in
structure UnfoldedPeriod where
  Y : s.Lower
  compact : (Y (m x)).IsStd
  F : s.InitialGrading l Y
  η : unitary (𝔸f s.L)
  t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ
  g : GInf s.L (s.initialSign Y)
  X : Type
  [group : NormedAddCommGroup X]
  [inner : InnerProductSpace ℂ X]
  [finite : FiniteDimensional ℂ X]
  T₀ : s.Source hx l hc ≃ₗ[ℂ] X
  P : X →ₗ[ℂ] (s.triangle Y).level (s.characters hx l hc).𝔪 0
  v : ℝ
  ν : ℝ
  d : ℝ
  w : ℝ
  hv : 0 < v
  hν : 0 < ν
  hd : 0 < d
  hw : 0 < w
  classes : Type
  [fintype : Fintype classes]
  point : classes → F.besselFin
  cutoff : classes → F.besselReal → ℝ
  sums : s.CommonSums hx l hc η Y F t₀ g point cutoff T₀ P v (d*w)
  gram : MixedGram ((Real.sqrt (v*ν) : ℂ)⁻¹ • P) (b a.Q x)

attribute [local instance] UnfoldedPeriod.group UnfoldedPeriod.inner
  UnfoldedPeriod.finite UnfoldedPeriod.fintype

variable (ha : ArchSize a.Q x) (q : s.UnfoldedPeriod hx l hc)

def rieszPeriod : s.Source hx l hc →ₗ[ℂ] (s.triangle q.Y).level (s.characters hx l hc).𝔪 0 :=
  s.lowerPeriod hx l hc q.Y ha q.F (((q.v / (q.d*q.w) : ℝ) : ℂ) • q.t₀) (q.g, 1)

set_option maxHeartbeats 900000 in
def unfolded_moment : Moment (V := s.Source hx l hc)
    (H := (s.triangle q.Y).level (s.characters hx l hc).𝔪 0)
    (s.rieszPeriod hx l hc ha q) (b a.Q x) :=
  s.period_moment hx l hc q.η q.Y ha q.F q.t₀ q.g q.T₀ _
    (s.mixed_of_sums hx l hc q.η q.Y q.F q.t₀ q.g q.point q.cutoff q.T₀ q.P
      q.hv q.hν q.hd q.hw q.sums) q.hv q.hν q.hd q.hw q.gram

theorem riesz_loss :
    (finrank ℂ (LinearMap.ker (s.rieszPeriod hx l hc ha q)) : ℝ) ≤
      ((b a.Q x : ℝ)⁻¹) ^ 12 * finrank ℂ (s.Source hx l hc) :=
  (s.unfolded_moment hx l hc ha q).loss

set_option maxHeartbeats 900000 in
def period_of_sums (u : s.ScalarAction hx l hc) (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)
    (c : ℂ) (h : ∀ φ ∈ s.traceSource hx l hc u,
      s.endpoint hx q.Y ha q.compact ((s.triangle q.Y).principalChain
        (s.characters hx l hc).u (o a.Q x) (R x ^ 8) (s.rieszPeriod hx l hc ha q φ)) = c • C φ) :
    s.PeriodComparison hx l hc u C ha where
  Y := q.Y
  compact := q.compact
  P := s.rieszPeriod hx l hc ha q
  moment := s.unfolded_moment hx l hc ha q
  scalar := c
  identity := h

end Colmez.ChosenBottom.Stage
