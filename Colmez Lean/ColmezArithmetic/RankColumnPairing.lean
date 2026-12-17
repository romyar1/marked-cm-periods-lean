import ColmezArithmetic.RankStageColumns
import ColmezArithmetic.StagePairing

/-!
# Pairing constructor for a geometric series model

The scale is computed from the common column multiplier, the principal
level volume and the covolume of the unipotent group.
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
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] Coordinates D₀) {d : ℂ}
    (C : Chart D₀ ((s.triangle Y).space 0 0) (s.characters hx l hc).𝔪 σ)

set_option maxHeartbeats 1600000 in
def pairing_of_columns (compact : (Y (m x)).IsStd)
    (hd : d ≠ 0) (hb : D₀.b = (b a.Q x : ℝ))
    (h : s.ColumnExpansion hx l hc Y η F t₀ g D₀ σ T₀ C d)
    (u : s.ScalarAction hx l hc) (A₀ : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)
    (z : ℂ) (hz : ∀ φ ∈ s.traceSource hx l hc u,
      s.endpoint hx Y ha compact ((s.triangle Y).principalChain
        (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
        (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • A₀ φ) :
    s.KernelPairing hx l hc u ha A₀ where
  Y := Y
  compact := compact
  F := F
  η := η
  t₀ := t₀
  g := g
  X := Coordinates D₀
  T₀ := T₀
  w := s.levelVolume hx l hc * ‖d‖ ^ 2 * D₀.unipotentCovolume
  positive := mul_pos (mul_pos (s.levelVolume_pos hx l hc)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))) D₀.unipotentCovolume_pos
  gram := s.filling_gram hx l hc Y ha η F t₀ g D₀ σ T₀
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)) hb
    (s.amplitude_of_columns hx l hc Y ha η F t₀ g D₀ σ T₀ C h)
  z := z
  comparison := hz

end Colmez.ChosenBottom.Stage
