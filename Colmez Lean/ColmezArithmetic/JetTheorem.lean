import ColmezArithmetic.AnalyticSectionTheorem
import ColmezArithmetic.StageJetModel

/-!
# Both formulas from rigidified models and common frames

At the terminal prime the rigidification on the original scheme
suffices. Elsewhere the coefficient field can be enlarged before
constructing the common frame for translated sections.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 900000 in
theorem period_and_height_of_jets (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (H : EmbeddingType K → ℝ) (hH : ∀ T, RealizedHeight (ω.comp j) T (H T))
    (hyz : RealAverage K H)
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.JetModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (T : EmbeddingType E) (h : ℝ),
      RealizedHeight (ω.comp j) T h →
      ((h - finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
        -artinZ K 0 (total (splitType (ω.comp j) T)) -
          conductor K (total (splitType (ω.comp j) T)) / 2) := by
  exact period_and_height_of_integers ω j P hp
    (fun x => by have := lineField_real x; exact Ray.gaussian (lineField x))
    H hH hyz (fun _ b => Scales.splitWindow (New.galoisClosureC b.F))
    (fun T ht b => ChosenBottom.integers_of_jets (ω := ω) (j := j) (τ := AlgHom.id ℚ K)
      (input T ht b))

end Colmez
