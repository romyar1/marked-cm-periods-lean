import ColmezArithmetic.NewmanQuadraticLocal

/-!
# Global norm identities for the quadratic conductor

The finite place sum may be taken over the support of the absolute
different even for the relative different. The sum of the two different
contributions is the logarithm of the quotient of absolute discriminants.
-/

noncomputable section
open Finset NumberField SharedLean.CM Module UniqueFactorizationMonoid
open scoped Classical
namespace Colmez

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

theorem different_rat_integers :
    differentIdeal (𝓞 ℚ) (𝓞 K) = differentIdeal ℤ (𝓞 K) := by
  have h : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
    rw [← Ideal.absNorm_eq_one_iff, absNorm_differentIdeal ℚ, discr_rat]
    rfl
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 ℚ) (𝓞 K), h, Ideal.map_top,
    ← Ideal.one_eq_top, mul_one]

variable [Algebra K L]

theorem differentSum_relative :
    differentSum L (fun P => multiplicity P (differentIdeal (𝓞 K) (𝓞 L))) =
      (Real.log (rootDiscr L / rootDiscr K) : ℂ) := by
  let I := differentIdeal (𝓞 K) (𝓞 L)
  have hi : I ≠ ⊥ := differentIdeal_ne_bot
  have hle : differentIdeal ℤ (𝓞 L) ≤ I := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 L)]
    exact Ideal.mul_le_left
  have hs : (normalizedFactors I).toFinset ⊆ differentSupport L := by
    intro P hP
    obtain ⟨hP, hd⟩ := (Ideal.mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp hP)
    exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff differentIdeal_ne_bot).mpr
      ⟨hP, hle.trans hd⟩)
  rw [differentSum, log_rootDiscr_ratio, log_norm_factorization hi, sum_div]
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  symm
  refine sum_subset hs fun P hP he => ?_
  have hn : ¬ P ∣ I := by
    intro hd
    apply he
    exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hi).mpr
      ⟨Ideal.isPrime_of_prime (prime_of_mem_differentSupport hP), Ideal.dvd_iff_le.mp hd⟩)
  rw [multiplicity_eq_zero_of_not_dvd hn, Nat.cast_zero, zero_mul, zero_div]

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E]
local notation "F" => maximalRealSubfield E

/-- Conductor of the induced character in the metric of the averaged theorem. -/
def quadraticLogDiscr (E : Type*) [Field E] [NumberField E] : ℝ :=
  Real.log (((discr E).natAbs : ℝ) / ((discr (maximalRealSubfield E)).natAbs : ℝ))

theorem quadratic_discriminant_log :
    genus (E ≃ₐ[ℚ] E) * ((Real.log (rootDiscr E) : ℂ) +
      Real.log (rootDiscr E / rootDiscr F)) = (quadraticLogDiscr E : ℂ) := by
  have hf : (finrank ℚ F : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  rw [genus, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    Real.log_div (SharedLean.CM.rootDiscr_pos E).ne' (SharedLean.CM.rootDiscr_pos F).ne',
    log_rootDiscr, log_rootDiscr, quadraticLogDiscr,
    Real.log_div (discr_abs_pos E).ne' (discr_abs_pos F).ne',
    ← finrank_mul_finrank ℚ F E, Algebra.IsQuadraticExtension.finrank_eq_two F E]
  push_cast
  field_simp
  ring

end Colmez
