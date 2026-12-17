import ColmezArithmetic.ModelTheorem
import ColmezArithmetic.PresentedPair
import ColmezArithmetic.SeparationRayCharacter

/-!
# The two formulas from geometric models and Gaussian summation

Here the average refers directly to real scheme heights. The conductor
and the primitive narrow-ray character over each inducing field are
constructed by class field theory. The remaining analytic assumption
is a statement about Gaussian sums for primitive odd ray characters.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

theorem abelian_theta_of_gaussian (x : K ≃ₐ[ℚ] K) (h : Ray.GaussianTheory (lineField x)) :
    AbelianTheta (lineField x) K := by
  have := lineField_abelian x
  exact Ray.line_theta_of_gaussian x h (Ray.primitive_lines _ _)

set_option maxHeartbeats 900000 in
theorem period_and_height_of_gaussian (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (theta : ∀ x : K ≃ₐ[ℚ] K, Ray.GaussianTheory (lineField x))
    (H : EmbeddingType K → ℝ) (hH : ∀ T, RealizedHeight (ω.comp j) T (H T))
    (hyz : RealAverage K H)
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.ChartModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (T : EmbeddingType E) (h : ℝ),
      RealizedHeight (ω.comp j) T h →
      ((h - finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
        -artinZ K 0 (total (splitType (ω.comp j) T)) -
          conductor K (total (splitType (ω.comp j) T)) / 2) := by
  choose B hB using fun T => RealizedHeight.model _ _ (hH T)
  have hy : RealAverage K (fun T => (B T).C.height) := by
    rw [show (fun T => (B T).C.height) = H from funext hB]
    exact hyz
  obtain ⟨hper,hh⟩ := period_and_height_of_models ω j P hp
    (fun x => abelian_theta_of_gaussian x (theta x)) B hy windows input
  refine ⟨hper,?_⟩
  intro E _ _ _ T h hr
  obtain ⟨A,rfl⟩ := RealizedHeight.model _ _ hr
  exact hh E T A

end Colmez
