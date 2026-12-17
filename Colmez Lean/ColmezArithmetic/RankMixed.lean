import ColmezArithmetic.RankStagePeriod
import ColmezArithmetic.RankScalar
import ColmezArithmetic.RankGram
import ColmezArithmetic.SeesawInitial

/-!
# The normalized unfolding and the unnormalized source period

The finite inverse translate acts on the same source level and
cancels the translate in the mixed pairing. The normalization of
the covector cancels both square roots. Together with the matrix
coefficient estimate this gives the kernel bound for the actual
Riesz representative on the principal level.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (η : unitary (𝔸f s.L))

def pretranslate : s.Source hx l hc ≃ₗ[ℂ] s.Source hx l hc :=
  let ρ := RankScalar.action (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
    ((s.levels hx l hc).L 0)
  LinearEquiv.ofBijective (ρ η⁻¹) (ρ.apply_bijective η⁻¹)

theorem translate_cancel (φ : s.Source hx l hc) :
    algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η)
      (s.pretranslate hx l hc η φ).val = φ.val := by
  change algFormRep _ _ _ (algFormRep _ _ (scalarFin (Rows x 0) η⁻¹) φ.val) = φ.val
  rw [map_inv, Representation.self_inv_apply]

variable [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x)
    (F : s.InitialGrading l Y) (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf s.L (s.initialSign Y))
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] X)
    (P₀ : X →ₗ[ℂ] (s.triangle Y).level (s.characters hx l hc).𝔪 0)
    {v ν d w : ℝ} (hv : 0 < v) (hν : 0 < ν) (hd : 0 < d) (hw : 0 < w)

/-- The normalized unfolding, including its finite displacement. -/
def MixedPairing (v ν d w : ℝ) : Prop :=
  ∀ (ψ : s.Source hx l hc) (y : (s.triangle Y).level (s.characters hx l hc).𝔪 0),
    ⟪y, P₀ (T₀ ψ)⟫_ℂ =
      ∫ r : F.besselGroup,
        F.sourceFn (((d ^ (-(1 / 2 : ℝ)) * (v / (w * Real.sqrt (v * (ν * d)))) : ℝ) : ℂ) • t₀)
          (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
            (scalarFin (Rows x 0) η) ψ.val) r *
            star (y.val (r.val * (g, 1))) ∂F.besselMeasure

variable (hpair : s.MixedPairing hx l hc η Y F t₀ g T₀ P₀ v ν d w)
include hv hν hd hw hpair

set_option maxHeartbeats 700000 in
omit [FiniteDimensional ℂ X] in
theorem period_unfolding (φ : s.Source hx l hc)
    (y : (s.triangle Y).level (s.characters hx l hc).𝔪 0) :
    ⟪y, s.lowerPeriod hx l hc Y ha F (((v / (d*w) : ℝ) : ℂ) • t₀) (g, 1) φ⟫_ℂ =
      (Real.sqrt (v*ν) : ℂ) * ⟪y, P₀ (T₀ (s.pretranslate hx l hc η φ))⟫_ℂ := by
  rw [s.lowerPeriod_pair, hpair, s.translate_cancel,
    ← Colmez.Seesaw.initial_covector_scale hv hν hd hw, Complex.ofReal_mul, mul_smul]
  simp only [Grading.sourceFn_smul_left, mul_assoc, integral_const_mul]

set_option maxHeartbeats 700000 in
def period_moment (hpair : s.MixedPairing hx l hc η Y F t₀ g T₀ P₀ v ν d w)
    (hv : 0 < v) (hν : 0 < ν) (hd : 0 < d) (hw : 0 < w)
    (hm : MixedGram P₀ (b a.Q x)) :
    Moment (V := s.Source hx l hc) (H := (s.triangle Y).level (s.characters hx l hc).𝔪 0)
      (s.lowerPeriod hx l hc Y ha F (((v / (d*w) : ℝ) : ℂ) • t₀) (g, 1)) (b a.Q x) :=
  let := s.principal_finite hx l hc Y ha
  hm.moment (V := s.Source hx l hc) _ ((s.pretranslate hx l hc η).trans T₀)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hv hν)).ne')
    (s.period_unfolding hx l hc η Y ha F t₀ g T₀ P₀ hv hν hd hw hpair)

end Colmez.ChosenBottom.Stage
