import ColmezArithmetic.RankStageKernel
import ColmezArithmetic.RankBesselSeries

/-!
# An actual series on the initial vertex

The source is translated by the central element before insertion.
The kernel formula proves the pointwise description, including its
volume. The Gram estimate for any nonzero rescaling therefore gives
the rank bound independently of the choice of finite class points.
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

def kernelMap : X →ₗ[ℂ] (s.triangle Y).level (s.characters hx l hc).𝔪 0 :=
  (s.levelVolume hx l hc : ℂ) •
    ((s.lowerPeriod hx l hc Y ha F t₀ (g,1)).comp
      ((RankScalar.action (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
        ((s.levels hx l hc).L 0) η).comp T₀.symm.toLinearMap))

theorem kernelMap_apply (ψ : s.Source hx l hc) :
    s.kernelMap hx l hc Y ha η F t₀ g T₀ (T₀ ψ) =
      (s.levelVolume hx l hc : ℂ) • s.lowerPeriod hx l hc Y ha F t₀ (g,1)
        (RankScalar.action (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
          ((s.levels hx l hc).L 0) η ψ) := by
  exact congrArg (fun φ : s.Source hx l hc ↦ (s.levelVolume hx l hc : ℂ) •
    s.lowerPeriod hx l hc Y ha F t₀ (g,1) (RankScalar.action (s.diagram hx).input
      ((s.diagram hx).sourceTwist 0) ((s.levels hx l hc).L 0) η φ)) (T₀.symm_apply_apply ψ)

include ha in
theorem initial_summable (p q : G s.L (s.initialSign Y)) :
    Summable (rationalTerm ((s.triangle Y).kernels 0 0 false) (s.initialJ hx l hc)
      ((s.triangle Y).space 0 0) p q) := by
  have : Nonempty (InitialRows x) := initial_rows_nonempty x
  exact rationalTerm_summable _ _ (s.initial_cusp hx Y ha) _ p q

set_option maxHeartbeats 1000000 in
theorem kernelMap_eval (ψ : s.Source hx l hc) (z : G s.L (s.initialSign Y)) :
    (s.kernelMap hx l hc Y ha η F t₀ g T₀ (T₀ ψ)).val z =
      besselSeries F t₀ (g,1) ((s.triangle Y).kernels 0 0 false) (s.initialJ hx l hc)
        (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
          (scalarFin (Rows x 0) η) ψ.val) z := by
  have : Nonempty (InitialRows x) := initial_rows_nonempty x
  let := s.principal_finite hx l hc Y ha
  rw [s.kernelMap_apply]
  exact (besselSeries_eq F (stage_string_odd hx) t₀ (g,1) _ (s.initialJ hx l hc)
    (s.initial_cusp hx Y ha) (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
      (scalarFin (Rows x 0) η) ψ.val) z).symm

variable [FiniteDimensional ℂ X] {c : ℂ}

set_option maxHeartbeats 1000000 in
def kernelMap_moment (hc₀ : c ≠ 0)
    (hm : MixedGram (c • s.kernelMap hx l hc Y ha η F t₀ g T₀) (b a.Q x)) :
    Moment (V := s.Source hx l hc) (H := (s.triangle Y).level (s.characters hx l hc).𝔪 0)
      (s.lowerPeriod hx l hc Y ha F t₀ (g,1)) (b a.Q x) := by
  let := s.principal_finite hx l hc Y ha
  have hv : c * (s.levelVolume hx l hc : ℂ) ≠ 0 :=
    mul_ne_zero hc₀ (Complex.ofReal_ne_zero.mpr (s.levelVolume_pos hx l hc).ne')
  refine hm.moment _ ((s.pretranslate hx l hc η).trans T₀) (inv_ne_zero hv) (fun φ y ↦ ?_)
  have he : RankScalar.action (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
      ((s.levels hx l hc).L 0) η (s.pretranslate hx l hc η φ) = φ :=
    Subtype.ext (s.translate_cancel hx l hc η φ)
  rw [LinearEquiv.trans_apply, LinearMap.smul_apply, s.kernelMap_apply, he,
    inner_smul_right]
  have hvol := inner_smul_right y (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ) (s.levelVolume hx l hc : ℂ)
  rw [hvol, ← mul_assoc c, inv_mul_cancel_left₀ hv]

end Colmez.ChosenBottom.Stage
