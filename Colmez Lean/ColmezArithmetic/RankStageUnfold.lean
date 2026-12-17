import ColmezArithmetic.RankBesselIntegral
import ColmezArithmetic.RankBesselOrbits
import ColmezArithmetic.RankPeriodComparison

/-!
# Unfolding on the actual source and initial test space

The volume of the finite subgroup is independent of both vectors.
The class computation for the series is the only mixed integral
identity required here.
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
    (η : unitary (𝔸f s.L)) [WeilData s.L] (Y : s.Lower)
    (F : s.InitialGrading l Y) (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf s.L (s.initialSign Y)) {C : Type} [Fintype C]
    (u : C → F.besselFin) (β : C → GInf s.L (s.initialSign Y) → ENNReal)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] X)
    (P : X →ₗ[ℂ] (s.triangle Y).level (s.characters hx l hc).𝔪 0)
    {v d : ℝ} (hd : 0 < d)

abbrev initialJ : Subgroup (Gf s.L (Column (Start (k x) (m x)) (Fin (Scales.t x)) 0)) :=
  (s.characters hx l hc).𝔪.levelOfSubgroup ⊥

def SeriesSum (v : ℝ) : Prop :=
  ∀ (ψ : s.Source hx l hc) (y : (s.triangle Y).level (s.characters hx l hc).𝔪 0),
    (∫ h, star (y.val h) * (P (T₀ ψ)).val h ∂((s.triangle Y).space 0 0).quotMeasure) =
      (v : ℂ) * s.realClassSum hx l hc η Y F t₀ g u (fun c r ↦ (β c r.val).toReal) ψ y

include hd in
set_option maxHeartbeats 1000000 in
theorem commonSums_of_series
    (hlev : BesselLevel F (s.initialJ hx l hc) ((s.levels hx l hc).L 0))
    (hreps : BesselReps F (s.initialJ hx l hc) u)
    (hβ : ∀ c, Measurable (β c))
    (hpart : ∀ c (r : GInf s.L (s.initialSign Y)),
      ∑' γ : besselStab F (s.initialJ hx l hc) (u c), β c (γ.val.val.val.1 * r) = 1)
    (hraw : s.SeriesSum hx l hc η Y F t₀ g u β T₀ P v) :
    ∃ w : ℝ, 0 < w ∧ s.CommonSums hx l hc η Y F t₀ g u (fun c r ↦ (β c r.val).toReal)
      T₀ P v (d*w) := by
  have hs : Odd (m x - 1) := by
    have := (half_edges hx).1
    have := m_pos x
    rw [Nat.odd_iff]
    omega
  have hcut := bessel_partition F (s.initialJ hx l hc) u β hreps hβ hpart
  obtain ⟨w,hw,hclass⟩ := weak_sum (κ := (s.diagram hx).input)
    (e := (s.diagram hx).sourceTwist 0) F hs (s.initialJ hx l hc) ((s.levels hx l hc).L 0)
      hlev u β hβ hcut
  refine ⟨w / d, div_pos hw hd, ?_⟩
  rw [mul_div_cancel₀ _ hd.ne']
  intro ψ y
  exact ⟨hraw ψ y, hclass t₀ g (RankScalar.action (s.diagram hx).input
    ((s.diagram hx).sourceTwist 0) ((s.levels hx l hc).L 0) η ψ)
    ((s.triangle Y).kernels 0 0 false) y⟩

end Colmez.ChosenBottom.Stage
