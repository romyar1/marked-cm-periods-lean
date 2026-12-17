import ColmezArithmetic.RankStageSeries
import ColmezArithmetic.RankBesselLevel

/-!
# Simultaneous refinement of the finite class decomposition

The auxiliary level is used only to partition the Bessel quotient.
The initial cusp kernel, target space and test functions stay at the
original principal level. The two expansions now hold for every
initial grading, without a compatibility assumption on that level.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory Measure
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x)
    (η : unitary (𝔸f s.L)) (F : s.InitialGrading l Y)
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign Y))
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] X)

def refinedJ : Subgroup (Gf s.L (InitialRows x)) :=
  (exists_bessel_level F (stage_string_odd hx) (s.initialJ hx l hc)
    ((s.levels hx l hc).L 0)).choose

instance refined_isLevel : IsLevel (s.refinedJ hx l hc Y F) :=
  (exists_bessel_level F (stage_string_odd hx) (s.initialJ hx l hc)
    ((s.levels hx l hc).L 0)).choose_spec.1

theorem refined_le : s.refinedJ hx l hc Y F ≤ s.initialJ hx l hc :=
  (exists_bessel_level F (stage_string_odd hx) (s.initialJ hx l hc)
    ((s.levels hx l hc).L 0)).choose_spec.2.1

theorem refined_fit :
    BesselLevel F (s.refinedJ hx l hc Y F) ((s.levels hx l hc).L 0) :=
  (exists_bessel_level F (stage_string_odd hx) (s.initialJ hx l hc)
    ((s.levels hx l hc).L 0)).choose_spec.2.2

set_option maxHeartbeats 1100000 in
theorem refined_weak_sum :
    ∃ w : ℝ, 0 < w ∧ ∀ (η : unitary (𝔸f s.L)) (t : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)
      (g : GInf s.L (s.initialSign Y)) (ψ : s.Source hx l hc)
      (y : (s.triangle Y).level (s.characters hx l hc).𝔪 0),
    (∫ r : F.besselGroup, F.sourceFn t (algFormRep (s.diagram hx).input
        ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η) ψ.val) r *
          star (y.val (r.val * (g, 1))) ∂F.besselMeasure) =
      (w : ℂ) * s.realClassSum hx l hc η Y F t g (besselPoint F (s.refinedJ hx l hc Y F))
        (fun c r ↦ (besselCutoff F (s.refinedJ hx l hc Y F) c r.val).toReal) ψ y := by
  let J := s.refinedJ hx l hc Y F
  obtain ⟨w,hw,h⟩ := weak_sum (κ := (s.diagram hx).input) (e := (s.diagram hx).sourceTwist 0)
    F (stage_string_odd hx) J ((s.levels hx l hc).L 0) (s.refined_fit hx l hc Y F)
    (besselPoint F J) (besselCutoff F J) (besselCutoff_measurable F J) (canonical_bessel_partition F J)
  refine ⟨w,hw,fun η t g ψ y ↦ ?_⟩
  exact h t g (RankScalar.action (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
    ((s.levels hx l hc).L 0) η ψ) ((s.triangle Y).kernels 0 0 false)
    ⟨y.val, levelSpace_anti (s.refined_le hx l hc Y F) y.prop⟩

def refinedVolume : ℝ := (s.refined_weak_sum hx l hc Y F).choose

theorem refinedVolume_pos : 0 < s.refinedVolume hx l hc Y F :=
  (s.refined_weak_sum hx l hc Y F).choose_spec.1

set_option maxHeartbeats 1000000 in
theorem refined_sums :
    s.CommonSums hx l hc η Y F t₀ g (besselPoint F (s.refinedJ hx l hc Y F))
      (fun c r ↦ (besselCutoff F (s.refinedJ hx l hc Y F) c r.val).toReal)
      T₀ (s.kernelMap hx l hc Y ha η F t₀ g T₀)
      (s.levelVolume hx l hc * s.refinedVolume hx l hc Y F) (s.refinedVolume hx l hc Y F) := by
  intro ψ y
  have hw := (s.refined_weak_sum hx l hc Y F).choose_spec.2 η t₀ g ψ y
  refine ⟨?_, hw⟩
  change ⟪y, s.kernelMap hx l hc Y ha η F t₀ g T₀ (T₀ ψ)⟫_ℂ = _
  let φ : s.Source hx l hc := RankScalar.action (s.diagram hx).input
    ((s.diagram hx).sourceTwist 0) ((s.levels hx l hc).L 0) η ψ
  have hp := (s.lowerPeriod_pair hx l hc Y ha F t₀ (g,1) φ y).trans hw
  rw [s.kernelMap_apply, Complex.ofReal_mul, mul_assoc]
  exact (inner_smul_right y (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)
    (s.levelVolume hx l hc : ℂ)).trans (congrArg (fun z ↦ (s.levelVolume hx l hc : ℂ) * z) hp)

end Colmez.ChosenBottom.Stage
