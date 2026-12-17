import ColmezArithmetic.StageCharts
import ColmezArithmetic.QuadraticMean
import ColmezArithmetic.SeriesTheorem

/-!
# The two formulas from eigencharts and the real quadratic mean

All input geometry is specified without reference to the unknown
periods. The single-pair identities are used on actual Betti cycles
both in the base field and on the enlarged models. This also fixes
the constant character. The mean height is in the real normalization.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

omit [IsGalois ℚ K] in
theorem quadraticBase_eq (K : Type) [Field K] [NumberField K] [IsCMField K] :
    quadraticBase K = lineField (1 : K ≃ₐ[ℚ] K) := by
  rw [quadraticBase, lineField, pairGroup, Set.pair_comm, Subgroup.closure_insert_one,
    Subgroup.zpowers_eq_closure]

omit [IsGalois ℚ K] in
theorem quadratic_theta (theory : ∀ x : K ≃ₐ[ℚ] K, AbelianTheta (lineField x) K) :
    AbelianTheta (quadraticBase K) K := by
  rw [quadraticBase_eq]
  exact theory 1

set_option maxHeartbeats 750000 in
theorem period_and_height_of_charts (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : PeriodRatios ω P)
    (theory : ∀ x : K ≃ₐ[ℚ] K, AbelianTheta (lineField x) K)
    (B : ∀ T : EmbeddingType K, CMModel (ω.comp j) T)
    (hB : ∀ T, (B T).Eigenchart)
    (hyz : RealAverage K (fun T => (B T).C.height))
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.ChartModels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (T : EmbeddingType L)
      (A : CMModel (ω.comp j) T), A.Eigenchart →
      (A.height : ℂ) = -artinZ K 0 (total (splitType (ω.comp j) T)) -
        conductor K (total (splitType (ω.comp j) T)) / 2) := by
  obtain ⟨S⟩ := (conjugation K).type_exists
  let T₀ := (typeEquiv K (ω.comp j)).symm S
  have h0 := hp.normalized (B T₀) (hB T₀)
  obtain ⟨hper,hheight⟩ := period_and_height_of_series ω j P h0 theory B
    (fun T => hp.symbols (B T) (hB T)) (hyz.to_complex K (quadratic_theta theory))
    windows (fun T ht b => ChosenBottom.series_of_charts hp (input T ht b))
  refine ⟨hper, ?_⟩
  intro L _ _ _ T A ha
  exact hheight L T A (hp.symbols A ha)

end Colmez
