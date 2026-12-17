import ColmezArithmetic.IntegerTheorem
import ColmezArithmetic.StageFrameModel

/-!
# Period and height formulas from the two pointwise comparisons

The integral tensor is constructed from the paired frames. At every
finite prime the local input concerns integral arguments only.
The other hypotheses are the period and height comparisons and
the analytic input of the integer-model theorem.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 900000 in
theorem period_and_height_of_frames (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (theta : ∀ x : K ≃ₐ[ℚ] K, Ray.GaussianTheory (lineField x))
    (H : EmbeddingType K → ℝ) (hH : ∀ T, RealizedHeight (ω.comp j) T (H T))
    (hyz : RealAverage K H)
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.FrameModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (T : EmbeddingType E) (h : ℝ),
      RealizedHeight (ω.comp j) T h →
      ((h - finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
        -artinZ K 0 (total (splitType (ω.comp j) T)) -
          conductor K (total (splitType (ω.comp j) T)) / 2) := by
  exact period_and_height_of_integers ω j P hp theta H hH hyz windows
    (fun T ht b => ChosenBottom.integers_of_frames (ω := ω) (j := j) (τ := AlgHom.id ℚ K)
      (input T ht b))

end Colmez
