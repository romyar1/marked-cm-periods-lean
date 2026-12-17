import ColmezArithmetic.StableExtension
import ColmezArithmetic.RationalTypes
import ColmezArithmetic.CanonicalMeanBound

/-!
# The period identity and the height lower bound for individual varieties

The first identity applies to any rational functional satisfying the marked
period identities. The lower bound needs only the potential CM signature.
Both statements use the stable height after the indicated metric conversion.
-/
noncomputable section
open New CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Real ComplexOrder
namespace Colmez

variable {M : Type} [Field M] [NumberField M]
    {X : Over (Spec (of M))} [IsAbelianScheme X]
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    {S : EmbeddingType E} (hX : PotentialSignature X S)
include hX

/-- The height identity of Colmez II.2.10(ii) on the given variety. -/
theorem PotentialSignature.faltings {K : Type} [Field K] [NumberField K]
    [IsCMField K] [IsGalois ℚ K] {ω : Qbar →ₐ[ℚ] ℂ} {h : RationalHeight}
    (hh : IsColmezHeight ω h) (j : K →ₐ[ℚ] Qbar) (ρ : E →ₐ[ℚ] K) :
    ((varietyHeight X - Module.finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
      -(h (typeClass j (ω.comp j) S) : ℂ) -
        conductor K (total (splitType (ω.comp j) S)) / 2 := by
  rw [hX.height_eq]
  exact IsColmezHeight.faltings j S hh ρ

/-- The Artin expression is real and bounds the converted stable height below. -/
theorem PotentialSignature.canonicalArtinHeight_le :
    canonicalArtinHeight S ≤
      ((varietyHeight X - Module.finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) := by
  rw [hX.height_eq]
  exact Colmez.canonicalArtinHeight_le S

/-- Equivalently, a real lower bound in the metric of the integral model. -/
theorem PotentialSignature.varietyHeight_lower_bound :
    (canonicalArtinHeight S).re + Module.finrank ℚ E / (4 : ℝ) * Real.log (2 * π) ≤
      varietyHeight X :=
  le_sub_iff_add_le.mp (Complex.le_def.mp hX.canonicalArtinHeight_le).1

end Colmez
