import ColmezArithmetic.SchemeTheorem
import ColmezArithmetic.PolarizedSign
import ColmezArithmetic.StageCompleteFamily
import ColmezArithmetic.MarkedProducts

/-!
# The marked theorem, the period formula, and stable Faltings heights

The marked estimate has no mean-value hypothesis. The period and
height formulas use one quadratic mean equation at the specified
normal field, including when the type belongs to a proper subfield.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar) (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (good : CompletedReduction)
include hp good

set_option maxHeartbeats 1200000 in
theorem marked_bound_of_reduction {S : EmbeddingType E}
    (A : CMModel (ω.comp j) S) (hA : A.Eigenchart) (i : Fin A.n) :
    threshold (artinZ K 1) (marked (splitType (ω.comp j) S) (A.τ i)) (rootDiscr E) ≤
      2 * (A.C.part A.D i : ℂ) := by
  obtain ⟨a⟩ := exists_chosen_bottom S ((ω.comp j).comp (A.τ i)) (A.mark i)
  exact ChosenBottom.sign_of_polarized A hA rfl hp
    (ChosenBottom.polarized_of_reduction (ω := ω) (j := j) (τ := A.τ i) a good)

set_option maxHeartbeats 1200000 in
theorem formulas_of_reduction (hyz : MeanFormula K) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (_ : F →ₐ[ℚ] K) (S : EmbeddingType F),
      (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S) :=
  period_and_height_of_schemes ω j P hp hyz good fun _ _ a =>
    ChosenBottom.polarized_of_reduction (ω := ω) (j := j) (τ := AlgHom.id ℚ K) a good

end Colmez
