import ColmezArithmetic.RationalHeight

/-! # Marks and type totals in CM⁰ for an arbitrary CM field -/
noncomputable section
open SharedLean.CM SharedLean.ScalarRelations NumberField Finset
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] [IsCMField K]
    (j : K →ₐ[ℚ] Qbar) (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E)

def classAtMark (τ : E →ₐ[ℚ] K) : CMZero :=
  cmMark j η ((Rect.normalOver η τ).induce S)

omit [IsCMField E] in
theorem classAtMark_cast (τ : E →ₐ[ℚ] K) :
    castValues ℚ ℂ (classAtMark j η S τ).val = pullAlong j (marked (splitType η S) τ) := by
  rw [← marked_normal_induction η τ S]
  exact rationalAt_cast j η _

omit [IsCMField E] in
theorem classAtMark_val (τ : E →ₐ[ℚ] K) :
    (classAtMark j η S τ).val = rationalMark j (splitType η S) τ := by
  have he := (classAtMark_cast j η S τ).trans (rationalMark_cast j (splitType η S) τ).symm
  exact funext fun g => (algebraMap ℚ ℂ).injective (congrFun he g)

def typeClass : CMZero :=
  ∑ τ ∈ univ.filter (· ∈ splitType η S), classAtMark j η S τ

omit [IsCMField E] in
theorem typeClass_cast :
    castValues ℚ ℂ (typeClass j η S).val = pullAlong j (total (splitType η S)) := by
  change castValues ℚ ℂ (CMZero.subtype _) = _
  rw [typeClass,map_sum,map_sum,total,map_sum]
  exact sum_congr rfl fun τ _ => classAtMark_cast j η S τ

variable {ω : Qbar →ₐ[ℚ] ℂ} {h : RationalHeight}

theorem IsColmezHeight.marked (hh : IsColmezHeight ω h) (τ : E →ₐ[ℚ] K)
    (ht : (ω.comp j).comp τ ∈ S.val) :
    (h (classAtMark j (ω.comp j) S τ) : ℂ) = markedPeriod S ((ω.comp j).comp τ) :=
  (hh.2 j ((Rect.normalOver (ω.comp j) τ).induce S) ht).trans (markedPeriod_induce_normal τ ht)

theorem IsColmezHeight.faltings (hh : IsColmezHeight ω h) (ρ : E →ₐ[ℚ] K) :
    (stableFaltingsHeight S : ℂ) = -(h (typeClass j (ω.comp j) S) : ℂ) -
      conductor K (total (splitType (ω.comp j) S)) / 2 := by
  obtain ⟨P,hP⟩ := exists_complexExtension h
  have hg := geometricPeriod_iff_colmezPeriod.mpr (hP.colmez_iff.mpr hh)
  have he := CompatibleRatios.total_error hg.ratios compatible_models j ρ S
  rw [discrepancy,LinearMap.sub_apply,LinearMap.comp_apply,dual_total,
    ← artinHeightAt_eq_canonical ρ (ω.comp j),artinHeightAt] at he
  rw [← hP,typeClass_cast]
  change _ = -periodOn P j (total (splitType (ω.comp j) S)) - _
  linear_combination -he

end Colmez
