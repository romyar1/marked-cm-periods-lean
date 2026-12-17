import ColmezArithmetic.RankRefinedClasses
import ColmezArithmetic.StageLift

/-!
# A sufficient condition for the stage seesaw

The finite partition may be refined without changing the space of
tests. One therefore needs the coefficient estimate for the actual
rational kernel and the seesaw comparison at the unscaled covector.
All normalizing factors are absorbed into a single common scalar.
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
    [FiniteDimensional ℂ X] (compact : (Y (m x)).IsStd)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hm : MixedGram ((Real.sqrt w : ℂ)⁻¹ • s.kernelMap hx l hc Y ha η F t₀ g T₀) (b a.Q x))

set_option maxHeartbeats 1200000 in
def kernelPeriod (compact : (Y (m x)).IsStd) (hw : 0 < w) (hd : 0 < d)
    (hm : MixedGram ((Real.sqrt w : ℂ)⁻¹ • s.kernelMap hx l hc Y ha η F t₀ g T₀) (b a.Q x)) :
    s.UnfoldedPeriod hx l hc where
  Y := Y
  compact := compact
  F := F
  η := η
  t₀ := t₀
  g := g
  X := X
  T₀ := T₀
  P := s.kernelMap hx l hc Y ha η F t₀ g T₀
  v := s.levelVolume hx l hc * s.refinedVolume hx l hc Y F
  ν := w / (s.levelVolume hx l hc * s.refinedVolume hx l hc Y F)
  d := d
  w := s.refinedVolume hx l hc Y F / d
  hv := mul_pos (s.levelVolume_pos hx l hc) (s.refinedVolume_pos hx l hc Y F)
  hν := div_pos hw (mul_pos (s.levelVolume_pos hx l hc) (s.refinedVolume_pos hx l hc Y F))
  hd := hd
  hw := div_pos (s.refinedVolume_pos hx l hc Y F) hd
  classes := BesselClasses F (s.refinedJ hx l hc Y F)
  point := besselPoint F (s.refinedJ hx l hc Y F)
  cutoff c r := (besselCutoff F (s.refinedJ hx l hc Y F) c r.val).toReal
  sums := by
    rw [mul_div_cancel₀ _ hd.ne']
    exact s.refined_sums hx l hc Y ha η F t₀ g T₀
  gram := by
    rw [mul_div_cancel₀ _ (mul_pos (s.levelVolume_pos hx l hc) (s.refinedVolume_pos hx l hc Y F)).ne']
    exact hm

set_option maxHeartbeats 1200000 in
theorem kernelPeriod_apply (φ : s.Source hx l hc) :
    s.rieszPeriod hx l hc ha (s.kernelPeriod hx l hc Y ha η F t₀ g T₀ compact hw hd hm) φ =
      (s.levelVolume hx l hc : ℂ) • s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ := by
  change s.lowerPeriod hx l hc Y ha F
    (((s.levelVolume hx l hc * s.refinedVolume hx l hc Y F /
      (d * (s.refinedVolume hx l hc Y F / d)) : ℝ) : ℂ) • t₀) (g,1) φ = _
  rw [mul_div_cancel₀ _ hd.ne', mul_div_cancel_right₀ _ (s.refinedVolume_pos hx l hc Y F).ne']
  apply ext_inner_left ℂ
  intro y
  have hvol := inner_smul_right y (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ) (s.levelVolume hx l hc : ℂ)
  rw [hvol, s.lowerPeriod_pair, s.lowerPeriod_pair]
  simp only [Grading.sourceFn_smul_left, mul_assoc, integral_const_mul]

variable (u : s.ScalarAction hx l hc)
    (A₀ : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)

include hw hm in
set_option maxHeartbeats 1200000 in
theorem seesaw_of_kernel (z : ℂ)
    (he : ∀ φ ∈ s.traceSource hx l hc u,
      s.endpoint hx Y ha compact ((s.triangle Y).principalChain
        (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
        (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • A₀ φ) :
    s.Seesaw hx l hc u ha A₀ := by
  let q := s.kernelPeriod hx l hc Y ha η F t₀ g T₀ compact hw zero_lt_one hm
  refine ⟨q, (s.levelVolume hx l hc : ℂ) * z, fun φ hφ ↦ ?_⟩
  change s.endpoint hx Y ha compact ((s.triangle Y).principalChain
    (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
    (s.rieszPeriod hx l hc ha (s.kernelPeriod hx l hc Y ha η F t₀ g T₀ compact hw zero_lt_one hm) φ)) = _
  rw [s.kernelPeriod_apply, map_smul, map_smul, he φ hφ, mul_smul]

end Colmez.ChosenBottom.Stage
