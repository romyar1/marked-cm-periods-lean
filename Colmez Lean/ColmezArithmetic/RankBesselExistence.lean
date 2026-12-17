import ColmezArithmetic.RankAdmissible
import ColmezArithmetic.RankBesselGauge
import ColmezArithmetic.RankBesselLocal
import ColmezArithmetic.RankRealGap

/-!
# Bessel systems for the marked filling

At every infinite place the initial Harish-Chandra parameter and
compact weight satisfy the stationary-point and local bound tests.
Choosing the resulting systems gives an admissible filling for the
selected integral Weil datum.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical

namespace Colmez.ChosenBottom.Stage
open Scales RankLocal

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x)

include h hc in
set_option maxHeartbeats 1400000 in
theorem exists_realType [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y) :
    ∃ B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f,
      s.RealType hx l Y F B := by
  let := s.fillingFrame hx l Y F
  let : NeZero s.f := ⟨((T_pos x).trans_le (s.marks hc).2.1).ne'⟩
  unfold RealType
  refine Classical.axiomOfChoice (r := fun (v : InfinitePlace s.L)
      (B : BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f) ↦
        Filling.IsDiscreteSeriesBessel B (s.fillingParam hx l Y F v) ((s.diagram hx).input v)) ?_
  intro v
  have H := s.bessel_bounds hx h.toArchSize h.huge h.degree hc v
  exact exists_besselSystem_of_isSteep
    (s.filling_steep hx l Y h.toArchSize F v)
    (s.filling_gap hx l Y h.toArchSize F v)
    H.degree (s.filling_abs hx l Y h.toArchSize F v)
    (s.source_real_weight hx h.toArchSize v)
    H.offset H.height H.ranks H.total H.excess H.base H.rank H.length H.places
    H.positive H.small (by simpa only [Nat.cast_add, Nat.cast_one] using H.schur)
    (s.real_place_sizes hx h.toArchSize h.huge) H.many

theorem exists_admissible (hr : a.SkewRoom x) :
    letI : WeilData s.L := s.weil.some.data
    ∀ (Y : s.Lower) (F : s.InitialGrading l Y),
      ∃ B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f,
        s.RealType hx l Y F B ∧ (s.fillingData hx l hc h B).IsAdmissible := by
  let : WeilData s.L := s.weil.some.data
  intro Y F
  obtain ⟨B,hB⟩ := s.exists_realType hx l hc h Y F
  exact ⟨B, hB, s.marked_admissible hx l hc h hr Y F B hB⟩

end Colmez.ChosenBottom.Stage
