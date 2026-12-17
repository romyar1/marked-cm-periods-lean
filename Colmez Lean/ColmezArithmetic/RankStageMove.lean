import ColmezArithmetic.RankGramTests
import ColmezArithmetic.RankBesselMove
import ColmezArithmetic.StagePairing

/-!
# Transport of the analytic estimate to the initial vertex

The two quotient volumes determine the scale. A pullback of principal
test forms suffices, even when the two ambient spaces have different
row labels and different Petersson norms.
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
    {ι' : Type} [Fintype ι'] [DecidableEq ι'] {ε' : ι' → ℤˣ}
    {V' : Space s.L ι' ε'} {a' : GInf s.L ε' → ℂ} {J' : Subgroup (Gf s.L ι')}
    {N' : s.L} {n' : ℕ} (F' : Grading V' N' (Rows x 0) n')
    (D₁ : TestChange ((s.triangle Y).space 0 0) V' ((s.triangle Y).kernels 0 0 false)
      a' (s.initialJ hx l hc) J')
    (H : BesselChange D₁ F F') (ho : Odd n')
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] X) (B : X →ₗ[ℂ] levelSpace (V'.formRep a') J')

def OutsidePeriod : Prop :=
  ∀ (ψ : s.Source hx l hc) (w : levelSpace (V'.formRep a') J'),
    ⟪w,B (T₀ ψ)⟫_ℂ =
      ∫ r : F'.besselGroup, F'.sourceFn t₀ (algFormRep (s.diagram hx).input
        ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η) ψ.val) r *
        star (w.val (r.val * (D₁.arch g,1))) ∂F'.besselMeasure

include H ho in
set_option maxHeartbeats 1100000 in
theorem moved_pair (he : s.OutsidePeriod hx l hc Y η t₀ g F' D₁ T₀ B)
    (w : levelSpace (V'.formRep a') J') (ψ : s.Source hx l hc) :
    ⟪D₁.pull w, s.kernelMap hx l hc Y ha η F t₀ g T₀ (T₀ ψ)⟫_ℂ =
      ((s.levelVolume hx l hc * besselRatio F F' : ℝ) : ℂ) * ⟪w,B (T₀ ψ)⟫_ℂ := by
  let φ : s.Source hx l hc := RankScalar.action (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
    ((s.levels hx l hc).L 0) η ψ
  have hv := inner_smul_right (D₁.pull w) (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)
    (s.levelVolume hx l hc : ℂ)
  rw [s.kernelMap_apply, hv, he ψ w, Complex.ofReal_mul, mul_assoc]
  refine congrArg ((s.levelVolume hx l hc : ℂ) * ·) ?_
  exact (s.lowerPeriod_pair hx l hc Y ha F t₀ (g,1) φ (D₁.pull w)).trans
    (H.period t₀ φ.val ho g w)

variable [FiniteDimensional ℂ X]

set_option maxHeartbeats 1100000 in
def moved_gram (H : BesselChange D₁ F F') (ho : Odd n')
    (he : s.OutsidePeriod hx l hc Y η t₀ g F' D₁ T₀ B) (gb : MixedGram B (b a.Q x)) :
    MixedGram ((Real.sqrt ((s.levelVolume hx l hc * besselRatio F F') ^ 2) : ℂ)⁻¹ •
      s.kernelMap hx l hc Y ha η F t₀ g T₀) (b a.Q x) := by
  let := s.principal_finite hx l hc Y ha
  have hv := mul_pos (s.levelVolume_pos hx l hc) (besselRatio_pos F F')
  refine gb.of_tests (fun w ↦ ⟨D₁.pull w, fun y ↦ ?_⟩)
  obtain ⟨ψ,rfl⟩ := T₀.surjective y
  rw [LinearMap.smul_apply, inner_smul_right, Real.sqrt_sq hv.le,
    s.moved_pair hx l hc Y ha η F t₀ g F' D₁ H ho T₀ B he w ψ,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hv.ne')]

set_option maxHeartbeats 1250000 in
def pairing_of_move (H : BesselChange D₁ F F') (ho : Odd n')
    (he : s.OutsidePeriod hx l hc Y η t₀ g F' D₁ T₀ B) (gb : MixedGram B (b a.Q x))
    (compact : (Y (m x)).IsStd) (u : s.ScalarAction hx l hc)
    (A₀ : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) (z : ℂ)
    (hz : ∀ φ ∈ s.traceSource hx l hc u,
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
  X := X
  T₀ := T₀
  w := (s.levelVolume hx l hc * besselRatio F F') ^ 2
  positive := pow_pos (mul_pos (s.levelVolume_pos hx l hc) (besselRatio_pos F F')) _
  gram := s.moved_gram hx l hc Y ha η F t₀ g F' D₁ T₀ B H ho he gb
  z := z
  comparison := hz

end Colmez.ChosenBottom.Stage
