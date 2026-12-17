import ColmezArithmetic.MeasuredQuotientLines
import ColmezArithmetic.RationalPairs

/-!
# The component bound directly on the two cotangent quotients

A denominator is defined by testing which multiples of a specified
vector lie in the quotient line. For the two marks those lines are
the actual quotients of the integral dual Lie lattices by all CM
scalar relations. Their tensor degree is independent of the
nonzero vectors used in the computation.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real nonZeroDivisors ComplexOrder
namespace Colmez
open Measured
namespace Measured
variable {L Q : Type} [Field L] [NumberField L] [AddCommGroup Q] [Module (𝓞 L) Q]
    (q : Q ≃ₗ[𝓞 L] 𝓞 L) (x : Lˣ)

theorem unique_quotient_ideal :
    ∃! I : FractionalIdeal (𝓞 L)⁰ L, ∀ a : L, a ∈ I ↔ ∃ v, (q v : L) = a * x := by
  refine ⟨rescaled x ⊤,quotient_denominator q x,?_⟩
  intro I hI
  ext a
  exact (hI a).trans (quotient_denominator q x a).symm

def quotientIdeal := (unique_quotient_ideal q x).exists.choose

theorem mem_quotientIdeal (a : L) : a ∈ quotientIdeal q x ↔ ∃ v, (q v : L) = a * x :=
  (unique_quotient_ideal q x).exists.choose_spec a

theorem quotientIdeal_eq : quotientIdeal q x = rescaled x ⊤ :=
  (unique_quotient_ideal q x).unique (mem_quotientIdeal q x) (quotient_denominator q x)

end Measured

variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}
    (A : CMModel η S) (b : A.Betti) (C : b.Comparison) (i : Fin A.n) (x y : A.Lˣ)

def quotientDegree : ℝ :=
  -C.periodRatio i x y + Real.log (2 * π) +
    valuation (quotientIdeal (A.firstQuotient i) x) +
    valuation (quotientIdeal (A.secondQuotient i) y)

theorem quotientDegree_eq (ha : A.Compatible) :
    quotientDegree A b C i x y = 2 * componentHeight S (η.comp (A.τ i)) := by
  rw [quotientDegree,C.periodRatio_eq,quotientIdeal_eq,quotientIdeal_eq,
    ← b.quotient_degree A,componentHeight_eq A ha]

theorem quotient_lower_bound [IsCMField K] (ha : A.Compatible) :
    (Real.log (rootDiscr E / (2 * π)) : ℂ) - Real.eulerMascheroniConstant +
      artinZ K 1 (oddPart (marked (splitType η S) (A.τ i))) ≤ (quotientDegree A b C i x y : ℂ) := by
  rw [quotientDegree_eq A b C i x y ha,componentHeight_eq A ha,Complex.ofReal_mul,Complex.ofReal_ofNat]
  exact sign_at_model A ha i

end Colmez
