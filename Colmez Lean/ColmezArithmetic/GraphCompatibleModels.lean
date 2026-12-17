import ColmezArithmetic.GraphPolarizedModel
import ColmezArithmetic.CoherentTransport
import ColmezArithmetic.RectErrors
import ColmezArithmetic.CanonicalTangentExistence

/-!
# Compatible models of the prescribed height over every splitting field

The embedding is arbitrary. Factor it through the fixed algebraic
closure, construct the dual pair, and keep its algebraic polarization
through all the subsequent extensions.
-/
noncomputable section
open New NumberField SharedLean.CM
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]

theorem dual_height_at (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E) (ρ : E →ₐ[ℚ] K) :
    DualHeight η S (typeHeight S) := by
  let ω : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let j := (splittingMap K ω).comp (splitMark η)
  have hj : ω.comp j = η := splitMark_spec ω η
  exact hj ▸ completedReduction.dual ω j S ρ

theorem compatible_models : CompatibleModels := by
  intro E K _ _ _ _ _ _ η S ρ
  exact (dual_height_at η S ρ).compatible_model CMExponential.simultaneous_transport

end Colmez
