import ColmezArithmetic.GeometricTheorem
import ColmezArithmetic.StageInteger

/-!
# The two formulas from polarized sections and integral expansions

The variables of the conditional theorem are separated into the period
comparison, the analytic data, height realizations and average, split
primes, and the integral geometry of the lifts.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 900000 in
theorem period_and_height_of_integers (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (theta : ∀ x : K ≃ₐ[ℚ] K, Ray.GaussianTheory (lineField x))
    (H : EmbeddingType K → ℝ) (hH : ∀ T, RealizedHeight (ω.comp j) T (H T))
    (hyz : RealAverage K H)
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.IntegerModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b) :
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
  let theory := fun x => abelian_theta_of_gaussian x (theta x)
  obtain ⟨S⟩ := (conjugation K).type_exists
  let T₀ := (typeEquiv K (ω.comp j)).symm S
  have h0 := hp.normalized (B T₀).model (B T₀).eigenchart
  obtain ⟨hper,hh⟩ := period_and_height_of_geometry ω j P h0 (heckeLines_of_abelian theory).toTheta
    (fun T => (B T).model) (fun T => hp.symbols (B T).model (B T).eigenchart)
    (hy.to_complex K (quadratic_theta theory)) windows
    (fun T ht b => ChosenBottom.geometries_of_integers (τ := AlgHom.id ℚ K)
      (j := j) (ω := ω) hp (input T ht b))
  refine ⟨hper,?_⟩
  intro E _ _ _ T h hr
  obtain ⟨A,rfl⟩ := RealizedHeight.model _ _ hr
  rw [← A.height_eq]
  exact hh E T A.model (hp.symbols A.model A.eigenchart)

end Colmez
