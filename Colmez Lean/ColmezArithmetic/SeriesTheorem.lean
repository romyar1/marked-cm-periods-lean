import ColmezArithmetic.GeometryTheorem
import ColmezArithmetic.StageSeries
import ColmezArithmetic.AbelianTheta

/-!
# The period and height formulas from the ideal series and geometric filling

For the analytic continuation only the theta inversion of a single
totally odd abelian character at a time is needed. The conductor scale,
the Euler comparison for induced characters, and the dual follow.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Real Classical
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 650000 in
theorem period_and_height_of_series (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : P 1 = (Real.log (2 * π) : ℂ)) (theory : ∀ x : K ≃ₐ[ℚ] K, AbelianTheta (lineField x) K)
    (B : ∀ T : EmbeddingType K, CMModel (ω.comp j) T)
    (hB : ∀ T, (B T).Symbols (periodOn P j))
    (hyz : YuanZhangAverage (artinZ K 0) (fun T => (B T).C.height))
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.SeriesModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b P) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (T : EmbeddingType L)
      (A : CMModel (ω.comp j) T), A.Symbols (periodOn P j) →
      (A.height : ℂ) = -artinZ K 0 (total (splitType (ω.comp j) T)) -
        conductor K (total (splitType (ω.comp j) T)) / 2) := by
  refine period_and_height_of_geometry ω j P hp (heckeLines_of_abelian theory).toTheta
    B hB hyz windows ?_
  intro T ht b
  exact ChosenBottom.geometries_of_series (input T ht b)

end Colmez
