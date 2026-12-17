import ColmezArithmetic.EigenModel
import ColmezArithmetic.ChartTheorem

/-!
# The two Colmez formulas from integral Hodge data

The height is the Faltings height of the actual scheme in the
normalization of the paper. The coefficient of log(2π) uses just
the degree of the CM field. The field need not be normal.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

omit [IsCMField K] in
theorem EigenModel.height_eq {E : Type} [Field E] [NumberField E] [IsCMField E]
    {η : K →ₐ[ℚ] ℂ} {T : EmbeddingType E} (A : EigenModel η T) :
    A.model.height = A.C.height - finrank ℚ E / (4 : ℝ) * Real.log (2 * π) := by
  have hd : (finrank ℚ E : ℝ) = 2 * (A.model.n : ℝ) := by
    exact_mod_cast A.model.size.symm
  rw [CMModel.height,hd]
  change A.C.height - _ = A.C.height - _
  ring

set_option maxHeartbeats 900000 in
theorem period_and_height_of_models (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (theory : ∀ x : K ≃ₐ[ℚ] K, AbelianTheta (lineField x) K)
    (B : ∀ T : EmbeddingType K, EigenModel (ω.comp j) T)
    (hyz : RealAverage K (fun T => (B T).C.height))
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.ChartModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (T : EmbeddingType E)
      (A : EigenModel (ω.comp j) T),
      ((A.C.height - finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
        -artinZ K 0 (total (splitType (ω.comp j) T)) -
          conductor K (total (splitType (ω.comp j) T)) / 2) := by
  obtain ⟨hp',hh⟩ := period_and_height_of_charts ω j P hp theory
    (fun T => (B T).model) (fun T => (B T).eigenchart) hyz windows input
  refine ⟨hp',?_⟩
  intro E _ _ _ T A
  rw [← A.height_eq]
  exact hh E T A.model A.eigenchart

end Colmez
