import ColmezArithmetic.CotangentTensor
import ColmezArithmetic.RationalTheorem

/-!
# Comparison and equality on the integral tensor

A rational functional satisfying the geometric normalization already
gives the component comparison. The single Galois mean makes the
error vanish for every nonzero section and every compatible model.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] [IsCMField K] {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar}
    {S : EmbeddingType E} {h : RationalHeight}
    (A : CMModel (ω.comp j) S) (i : Fin A.n) (ha : A.Compatible)
    (v : A.cotangentTensor i) (hv : v ≠ 0)

include ha hv in
theorem IsColmezHeight.tensor_comparison (hh : IsColmezHeight ω h) :
    let a : (K ≃ₐ[ℚ] K) → ℂ := SharedLean.CM.marked (splitType (ω.comp j) S) (A.τ i)
    (integralDegree (A.tensorMetric i) v : ℂ) =
      threshold (artinZ K 1) a (rootDiscr E) +
        2 * (artinZ K 0 (dual a) - (h (classAtMark j (ω.comp j) S (A.τ i)) : ℂ)) := by
  dsimp only
  rw [A.tensor_degree i v hv,Complex.ofReal_mul,Complex.ofReal_ofNat,A.component_threshold i,
    markedPeriod_error A ha, IsColmezHeight.marked j S hh _ (A.mark i)]

include ha hv in
theorem CMModel.tensor_equality (avg : YuanZhang K) :
    (integralDegree (A.tensorMetric i) v : ℂ) =
      (Real.log (rootDiscr E / (2 * π)) : ℂ) - Real.eulerMascheroniConstant +
        artinZ K 1 (oddPart (marked (splitType (ω.comp j) S) (A.τ i))) := by
  have he := ComponentPositive.error_zero (component_positive ω)
    compatible_models ((yuanZhang_iff K).mp avg) A ha i
  rw [A.tensor_degree i v hv,Complex.ofReal_mul,Complex.ofReal_ofNat,A.component_threshold i,
    he,mul_zero,add_zero]
  rfl

end Colmez
