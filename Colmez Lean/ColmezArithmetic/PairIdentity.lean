import ColmezArithmetic.ComparisonArch
import ColmezArithmetic.MeasuredValues

/-!
# The two orders of the defining period identity

Evaluate both differential classes on the same Betti generator,
and use the fractional denominator of each class in the local
tensor lattice. These two equations force the Tate value and the
value on the marked function, without using an average.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez.CMModel.Betti.Comparison
open Measured
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} {A : CMModel η S} {b : A.Betti}
    (C : b.Comparison) (i : Fin A.n) (x y : A.Lˣ)

def PairIdentity (P : Functional (K ≃ₐ[ℚ] K)) : Prop :=
  let w := valuation (rescaled x (cotangentIdeal A.τ A.φ A.C.lattice A.frame i))
  let z' := valuation (rescaled y⁻¹ (reciprocalIdeal A.transposeLabels A.φ A.D.lattice i))
  2 * P (marked (splitType η S) (A.τ i)) = ((C.periodRatio i x y - (w - z') : ℝ) : ℂ) ∧
  2 * P (marked (splitType η S) (A.transposeLabels i)) = ((C.inverseRatio i x y - (z' - w) : ℝ) : ℂ)

theorem pair_iff (ha : A.Compatible) (P : Functional (K ≃ₐ[ℚ] K)) :
    C.PairIdentity i x y P ↔ P 1 = (Real.log (2 * π) : ℂ) ∧
      P (marked (splitType η S) (A.τ i)) = markedPeriod S (η.comp (A.τ i)) := by
  have ht := congrArg Complex.ofReal (C.tate_log i x y)
  have hp := congrArg P (marked_opposite_add η S (A.τ i))
  rw [map_add] at hp
  change P (marked (splitType η S) (A.τ i)) + P (marked (splitType η S) (A.transposeLabels i)) = _ at hp
  rw [markedPeriod_eq_fractional A ha b i x y,← C.periodRatio_eq]
  dsimp only [PairIdentity]
  push_cast at ht ⊢
  constructor
  · rintro ⟨h,h'⟩
    constructor
    · linear_combination h / 2 + h' / 2 + ht / 2 - hp
    · linear_combination h / 2
  · rintro ⟨h,h'⟩
    constructor
    · linear_combination 2 * h'
    · linear_combination 2 * hp + 2 * h - 2 * h' - ht

end Colmez.CMModel.Betti.Comparison
