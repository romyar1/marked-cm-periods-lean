import ColmezArithmetic.StageInitial
import ColmezArithmetic.RankStandardPeriod

/-!
# The initial comparison in standard Bessel coordinates

The point and the real type determine the frame, the source coordinates
and the change of measure. Only the series with its weak period identity
and the comparison at the opposite end of the triangle are required.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (ha : ArchSize a.Q x)
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)

    (Y : s.Lower) (F : s.InitialGrading l Y) (η : unitary (𝔸f s.L))
    (compact : (Y (m x)).IsStd)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)
    (hB : s.RealType hx l Y F B) (hp : s.InitialPoint hx l hc η Y F)

set_option maxHeartbeats 1400000 in
def EndpointComparison (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign Y)) : Prop :=
  ∃ z : ℂ, ∀ φ ∈ s.traceSource hx l hc u,
    s.endpoint hx Y ha compact ((s.triangle Y).principalChain
      (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
      (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • C φ

set_option maxHeartbeats 1600000 in
theorem initial_of_period (q : s.StandardPeriod hx l hc h Y F η B hB hp)
    (he : s.EndpointComparison hx l hc u ha C Y F compact q.t₀ q.g) :
    Nonempty (s.InitialComparison hx l hc h u ha C Y F B) := by
  obtain ⟨z,hz⟩ := he
  exact ⟨⟨compact, η⁻¹, q.t₀, q.g, s.pointFrame hx l hc h Y F η B hp,
    s.fillingCoords hx l hc h Y F B hB, q.multiplier, q.multiplier_ne_zero,
    q.column, z, hz⟩⟩

set_option maxHeartbeats 1700000 in
def StandardInput : Prop :=
  ∃ (Y : s.Lower) (F : s.InitialGrading l Y) (η : unitary (𝔸f s.L))
    (hstd : (Y (m x)).IsStd) (hp : s.InitialPoint hx l hc η Y F),
    F.genericConst = s.initialConstant l ∧
    ∀ B (hB : s.RealType hx l Y F B), (s.fillingData hx l hc h B).IsAdmissible →
      ∃ q : s.StandardPeriod hx l hc h Y F η B hB hp,
        s.EndpointComparison hx l hc u ha C Y F hstd q.t₀ q.g

set_option maxHeartbeats 1700000 in
theorem initial_of_standard (hr : a.SkewRoom x)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) (hi : W.α⁻¹.val ∈ Ô s.L)
    (q : s.StandardInput hx l hc h u ha C) : s.InitialData hx l hc h u ha C := by
  obtain ⟨Y,F,η,hstd,hp,_,hq⟩ := q
  refine ⟨Y,F,fun B hB => ?_⟩
  have ht := s.fillingData_admissible hx l hc h hr hj hi Y F B hB
  obtain ⟨q,hq'⟩ := hq B hB ht
  exact s.initial_of_period hx l hc h u ha C Y F η hstd B hB hp q hq'

end Colmez.ChosenBottom.Stage
