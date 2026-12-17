import ColmezArithmetic.JetTheorem
import ColmezArithmetic.StagePolarizedModel

/-!
# The marked period and stable height formulas from marked polarizations

The stage hypothesis only uses the model, a projective embedding of its
complex fibre, the integral polarization and division markings.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 900000 in
theorem period_and_height_of_polarizations (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (H : EmbeddingType K → ℝ) (hH : ∀ T, RealizedHeight (ω.comp j) T (H T))
    (hyz : RealAverage K H)
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.PolarizedModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (T : EmbeddingType E) (h : ℝ),
      RealizedHeight (ω.comp j) T h →
      ((h - finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
        -artinZ K 0 (total (splitType (ω.comp j) T)) -
          conductor K (total (splitType (ω.comp j) T)) / 2) := by
  exact period_and_height_of_jets ω j P hp H hH hyz
    (fun T ht b => ChosenBottom.jets_of_rigid (ω := ω) (j := j) (τ := AlgHom.id ℚ K)
      (ChosenBottom.rigid_of_polarized (ω := ω) (j := j) (τ := AlgHom.id ℚ K) (input T ht b)))

end Colmez
