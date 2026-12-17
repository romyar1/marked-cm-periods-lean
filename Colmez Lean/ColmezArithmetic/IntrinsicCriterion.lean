import ColmezArithmetic.IntrinsicInduction
import ColmezArithmetic.YuanZhang

/-!
# Both approximate criteria with intrinsic component degrees

An arbitrarily small loss on varying CM extensions suffices. The
period comparison for each induced type follows here from the
geometric measurements and the intrinsic induction identity.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical ComplexOrder
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod}

/-- Proposition prop:onesign at a fixed embedding of a Galois CM field. -/
theorem GeometricPeriod.approx_criteria (hp : GeometricPeriod ω P) (j : K →ₐ[ℚ] Qbar)
    (avg : YuanZhang K) :
    (PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ↔
      ApproxLower (ω.comp j) (artinZ K 1) intrinsicHeights) ∧
    (PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ↔
      ApproxUpper (ω.comp j) (artinZ K 1) intrinsicHeights) := by
  have h₁ : periodOn P j 1 = artinZ K 0 1 := by
    rw [periodOn_one,artinZ_trivial,trivial_log_derivative,hp.1]
  have ha : AverageZero (conjugation K) (discrepancy (periodOn P j) (artinZ K 0)) := by
    have hm := (yuanZhang_iff K).mp avg
    have e := CompatibleRatios.sum_zero hp.ratios compatible_models j (AlgHom.id ℚ K) hm.sum_height
    simp_rw [split_total] at e
    exact (Fintype.sum_equiv (typeEquiv K (ω.comp j)) _ _ (fun _ => rfl)).symm.trans e
  exact period_iff_approx (ω.comp j) (periodOn P j) (artinZ K 0) (artinZ K 1)
    (conductor K) intrinsicHeights h₁ (artinZ_trivial K) (conductor_one K)
    (cm_lineTheory K).functionalEquation (CompatibleRatios.represents hp.ratios j).induced ha

end Colmez
