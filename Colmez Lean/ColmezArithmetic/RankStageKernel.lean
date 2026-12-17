import ColmezArithmetic.RankStageUnfold
import ColmezArithmetic.RankBesselRepresentatives

/-!
# The kernel at the initial vertex

The first left block of the theta triangle has enough separation for
the rational kernel formula. The Bessel classes and their cutoffs are
chosen from the actual principal level.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory Measure Fintype
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x)

abbrev InitialRows (x : ℕ) := Column (Start (k x) (m x)) (Fin (Scales.t x)) 0

theorem initial_rows_nonempty (x : ℕ) : Nonempty (InitialRows x) :=
  card_pos_iff.mp (by change 0 < card (Start (k x) (m x)); rw [start_card]; have := m_pos x; omega)

private theorem left_gap (n n' : ℕ) (h : n ≤ n') :
    500 * n ^ 3 + 13 * n ^ 3 ≤ 500 * (n+n') ^ 3 := by
  have hle := Nat.pow_le_pow_left (Nat.add_le_add_left h n) 3
  rw [← two_mul, mul_pow] at hle
  omega

include ha hx in
theorem initial_cusp :
    IsCuspKernel (13 * card (InitialRows x) ^ 3) ((s.triangle Y).kernels 0 0 false) := by
  have : Nonempty (Start (k x) (m x)) := initial_rows_nonempty x
  apply isCuspKernel_typeKernel
  intro w
  apply ((s.lower_matches hx Y ha).horiz 0 0 (m_pos x) w).hasGap_left.mono
  apply left_gap
  rw [column_card, column_card]
  omega

variable (η : unitary (𝔸f s.L)) (F : s.InitialGrading l Y)
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign Y))

def levelVolume : ℝ := volume.real (s.initialJ hx l hc : Set (Gf s.L (InitialRows x)))

omit [WeilData s.L] in
theorem levelVolume_pos : 0 < s.levelVolume hx l hc :=
  measureReal_pos_of_isLevel _

theorem stage_string_odd {r : ℕ} (h : 8 ≤ r) : Odd (m r - 1) := by
  have := (half_edges h).1
  have := m_pos r
  rw [Nat.odd_iff]
  omega

abbrev InitialLevelFit := BesselLevel F (s.initialJ hx l hc) ((s.levels hx l hc).L 0)

variable (hlev : s.InitialLevelFit hx l hc Y F)
include hlev in
set_option maxHeartbeats 950000 in
theorem stage_weak_sum :
    ∃ w : ℝ, 0 < w ∧ ∀ (η : unitary (𝔸f s.L)) (t : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)
      (g : GInf s.L (s.initialSign Y)) (ψ : s.Source hx l hc)
      (y : (s.triangle Y).level (s.characters hx l hc).𝔪 0),
    (∫ r : F.besselGroup, F.sourceFn t (algFormRep (s.diagram hx).input
        ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η) ψ.val) r *
          star (y.val (r.val * (g, 1))) ∂F.besselMeasure) =
      (w : ℂ) * s.realClassSum hx l hc η Y F t g (besselPoint F (s.initialJ hx l hc))
        (fun c r ↦ (besselCutoff F (s.initialJ hx l hc) c r.val).toReal) ψ y := by
  obtain ⟨w,hw,h⟩ := weak_sum (κ := (s.diagram hx).input) (e := (s.diagram hx).sourceTwist 0)
    F (stage_string_odd hx) (s.initialJ hx l hc) ((s.levels hx l hc).L 0) hlev
    (besselPoint F (s.initialJ hx l hc)) (besselCutoff F (s.initialJ hx l hc))
    (besselCutoff_measurable F (s.initialJ hx l hc)) (canonical_bessel_partition F (s.initialJ hx l hc))
  exact ⟨w,hw, fun η t g ψ y ↦ h t g (RankScalar.action (s.diagram hx).input
    ((s.diagram hx).sourceTwist 0) ((s.levels hx l hc).L 0) η ψ)
    ((s.triangle Y).kernels 0 0 false) y⟩

def besselVolume (hlev : s.InitialLevelFit hx l hc Y F) : ℝ :=
  (s.stage_weak_sum hx l hc Y F hlev).choose

theorem besselVolume_pos : 0 < s.besselVolume hx l hc Y F hlev :=
  (s.stage_weak_sum hx l hc Y F hlev).choose_spec.1

end Colmez.ChosenBottom.Stage
