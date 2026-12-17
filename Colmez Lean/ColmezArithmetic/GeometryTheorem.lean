import ColmezArithmetic.LineTheorem
import ColmezArithmetic.StageGeometry

/-!
# The two formulas from geometric stages and abelian theta series

The common field of definition of finitely many upper integrals is
constructed in the proof. The two unfolded sums are derived from
the lower kernel, using only a refinement of its auxiliary partition.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Real Classical
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 650000 in
theorem period_and_height_of_geometry (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : P 1 = (Real.log (2 * π) : ℂ)) (theory : LineTheta K)
    (B : ∀ T : EmbeddingType K, CMModel (ω.comp j) T)
    (hB : ∀ T, (B T).Symbols (periodOn P j))
    (hyz : YuanZhangAverage (artinZ K 0) (fun T => (B T).C.height))
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.Geometries (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b P) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (T : EmbeddingType L)
      (A : CMModel (ω.comp j) T), A.Symbols (periodOn P j) →
      (A.height : ℂ) = -artinZ K 0 (total (splitType (ω.comp j) T)) -
        conductor K (total (splitType (ω.comp j) T)) / 2) := by
  refine period_and_height_of_lines ω j P hp theory.toTheory B hB hyz windows ?_
  intro T ht b
  exact ChosenBottom.lifts_of_geometry (B T) (input T ht b)

end Colmez
