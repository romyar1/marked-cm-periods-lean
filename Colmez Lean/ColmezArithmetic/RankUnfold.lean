import ColmezArithmetic.RankMixed
import Lib.Weil.Periods.RealAndFinitePoints

/-!
# Common class integrals for the two unfoldings

Both sums use the same finite class points, real cutoffs, test
argument and source translate. Normalize the series by its volume
and covolume, then identify its mixed pairing with the period.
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
    (u : C → F.besselFin) (cut : C → F.besselReal → ℝ)

/-- The common sum after unfolding, before either measure factor. -/
def realClassSum (ψ : s.Source hx l hc)
    (y : (s.triangle Y).level (s.characters hx l hc).𝔪 0) : ℂ :=
  ∑ c, ∫ r : F.besselReal, cut c r •
    (F.sourceFn t₀ (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
      (scalarFin (Rows x 0) η) ψ.val) (F.besselProdEquiv (r, u c)) *
      star (y.val (r.val * g, (u c).val))) ∂haar

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] X)
    (P : X →ₗ[ℂ] (s.triangle Y).level (s.characters hx l hc).𝔪 0)
    {v ν d w : ℝ} (hv : 0 < v) (hν : 0 < ν) (hd : 0 < d) (hw : 0 < w)

/-- The exact class expansions for the Petersson integral of the
series and the integral over the Bessel quotient. -/
def CommonSums (v w₁ : ℝ) : Prop :=
  ∀ (ψ : s.Source hx l hc) (y : (s.triangle Y).level (s.characters hx l hc).𝔪 0),
    let Z := s.realClassSum hx l hc η Y F t₀ g u cut ψ y
    (∫ h, star (y.val h) * (P (T₀ ψ)).val h ∂((s.triangle Y).space 0 0).quotMeasure) =
        (v : ℂ) * Z ∧
    (∫ r : F.besselGroup, F.sourceFn t₀ (algFormRep (s.diagram hx).input
        ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η) ψ.val) r *
          star (y.val (r.val * (g, 1))) ∂F.besselMeasure) = (w₁ : ℂ) * Z

include hv hν hd hw in
set_option maxHeartbeats 650000 in
theorem mixed_of_sums (h : s.CommonSums hx l hc η Y F t₀ g u cut T₀ P v (d*w)) :
    s.MixedPairing hx l hc η Y F t₀ g T₀ ((Real.sqrt (v*ν) : ℂ)⁻¹ • P) v ν d w := by
  intro ψ y
  obtain ⟨h₁, h₂⟩ := h ψ y
  change ⟪y, P (T₀ ψ)⟫_ℂ = _ at h₁
  rw [LinearMap.smul_apply, inner_smul_right, h₁]
  simp only [Grading.sourceFn_smul_left, mul_assoc, integral_const_mul]
  rw [h₂]
  have hs := congrArg (fun q : ℝ ↦ (q : ℂ))
    (Colmez.Seesaw.initial_covector_scale hv hν hd hw)
  change ((Real.sqrt (v * ν) * (d ^ (-(1 / 2 : ℝ)) *
    (v / (w * Real.sqrt (v * (ν * d))))) : ℝ) : ℂ) = _ at hs
  rw [Complex.ofReal_mul] at hs
  have hne : (Real.sqrt (v*ν) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hv hν)).ne'
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel_left₀ hne,
    ← mul_assoc, ← mul_assoc, hs, ← Complex.ofReal_mul, div_mul_cancel₀ _ (mul_pos hd hw).ne']

end Colmez.ChosenBottom.Stage
