import ColmezArithmetic.RationalTypes
import ColmezArithmetic.MeasuredEvaluation

/-!
# The two ordered values of ht on rational classes

Both finite lattices can be tested in the same scalar dual.
The logarithmic formula holds with all choices of the two
differentials, on every compatible model. The second equality
includes the label outside the chosen CM type.
-/
noncomputable section
open SharedLean.CM SharedLean.ScalarRelations NumberField
open scoped Classical Real
namespace Colmez
open Measured
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] [IsCMField K] {ω : Qbar →ₐ[ℚ] ℂ} {h : RationalHeight}
    {S : EmbeddingType E} (j : K →ₐ[ℚ] Qbar) (A : CMModel (ω.comp j) S)

omit [IsCMField E] in
theorem ComplexExtension.at_mark {P : AbsolutePeriod} (he : ComplexExtension h P)
    (η : K →ₐ[ℚ] ℂ) (τ : E →ₐ[ℚ] K) :
    periodOn P j (marked (splitType η S) τ) = (h (classAtMark j η S τ) : ℂ) := by
  rw [← he,classAtMark_cast]
  rfl

theorem IsColmezHeight.pair (hh : IsColmezHeight ω h) (ha : A.Compatible)
    (b : A.Betti) (C : b.Comparison) (i : Fin A.n) (x y : A.Lˣ) :
    let I := rescaled x (cotangentIdeal A.τ A.φ A.C.lattice A.frame i)
    let J := rescaled y⁻¹ (reciprocalIdeal A.transposeLabels A.φ A.D.lattice i)
    (2 * h (classAtMark j (ω.comp j) S (A.τ i)) = C.periodRatio i x y -
      (valuation I - valuation J)) ∧
    (2 * h (classAtMark j (ω.comp j) S (A.transposeLabels i)) = C.inverseRatio i x y -
      (valuation J - valuation I)) ∧
    (∀ a d : A.L, (a ∈ I ∧ d ∈ J) ↔
      ∀ p : Ideal (𝓞 A.L), p.IsMaximal → ∀ l : A.LocalLines p, l.Paired →
        l.differentialTest i x a ∧ l.reciprocalTest i y d) := by
  obtain ⟨P,hP⟩ := exists_complexExtension h
  have e := ColmezPeriod.at_pair (hP.colmez_iff.mpr hh) j A ha b C i x y
  dsimp only [CMModel.Betti.Comparison.PairIdentity] at e
  rw [ComplexExtension.at_mark j hP,ComplexExtension.at_mark j hP] at e
  refine ⟨Complex.ofReal_injective ?_,Complex.ofReal_injective ?_,A.common_denominators i x y⟩
  · rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact e.1
  · rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact e.2

end Colmez
