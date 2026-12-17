import ColmezArithmetic.RankStageBlocks
import ColmezArithmetic.RankFillingGram

/-!
# Seesaw from the geometric amplitude identity

The principal normalization, unitary Bessel translation and second-moment
bound are derived here. The compact endpoint is tested on the unscaled
Riesz period with a single scalar on the simultaneous trace kernel.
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
open RankFilling

variable {𝔰 : Shape} (D₀ : Filling s.L 𝔰) [D₀.IsAdmissible]
    (σ : D₀.ResidueGL →* s.ResidueGroup hx l hc)
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] Coordinates D₀) {c : ℝ}

set_option maxHeartbeats 1200000 in
def filling_gram (hc₀ : 0 < c) (hb : D₀.b = (b a.Q x : ℝ))
    (he : s.AmplitudeIdentity hx l hc Y η F t₀ g D₀ σ T₀ c) :
    MixedGram ((Real.sqrt (s.levelVolume hx l hc * c * D₀.unipotentCovolume) : ℂ)⁻¹ •
      s.kernelMap hx l hc Y ha η F t₀ g T₀) (b a.Q x) := by
  let := s.stage_locally_unramified
  rw [← hb]
  exact RankFilling.gram (s.filling_blocks hx l hc Y ha η F t₀ g D₀ σ T₀ hc₀ he)

set_option maxHeartbeats 1500000 in
theorem seesaw_of_filling (compact : (Y (m x)).IsStd)
    (hc₀ : 0 < c) (hb : D₀.b = (b a.Q x : ℝ))
    (he : s.AmplitudeIdentity hx l hc Y η F t₀ g D₀ σ T₀ c)
    (u : s.ScalarAction hx l hc) (A₀ : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)
    (z : ℂ) (hz : ∀ φ ∈ s.traceSource hx l hc u,
      s.endpoint hx Y ha compact ((s.triangle Y).principalChain
        (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
        (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • A₀ φ) :
    s.Seesaw hx l hc u ha A₀ := by
  have hw := mul_pos (mul_pos (s.levelVolume_pos hx l hc) hc₀) D₀.unipotentCovolume_pos
  exact s.seesaw_of_kernel hx l hc Y ha η F t₀ g T₀ compact hw
    (s.filling_gram hx l hc Y ha η F t₀ g D₀ σ T₀ hc₀ hb he) u A₀ z hz

end Colmez.ChosenBottom.Stage
