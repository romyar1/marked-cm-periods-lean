import SharedLean.CM.Discriminant
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Normalized finite-place summation over a number field. -/
noncomputable section
open Finset NumberField Module UniqueFactorizationMonoid
open scoped Classical
namespace SharedLean.CM
variable {K : Type*} [Field K] [NumberField K]

def differentSupport (K : Type*) [Field K] [NumberField K] : Finset (Ideal (𝓞 K)) :=
  (normalizedFactors (differentIdeal ℤ (𝓞 K))).toFinset

theorem prime_of_mem_differentSupport {P : Ideal (𝓞 K)} (h : P ∈ differentSupport K) :
    Prime P := prime_of_normalized_factor P (Multiset.mem_toFinset.mp h)

theorem log_norm_factorization {I : Ideal (𝓞 K)} (hi : I ≠ ⊥) :
    Real.log (I.absNorm : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset, multiplicity P I * Real.log (P.absNorm : ℝ) := by
  have hp (P : Ideal (𝓞 K)) (h : P ∈ (normalizedFactors I).toFinset) : Prime P :=
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp h)
  have e := Ideal.prod_normalizedFactors_eq_self hi
  rw [prod_multiset_count] at e
  conv_lhs => rw [← e, map_prod, Nat.cast_prod]
  rw [Real.log_prod]
  · refine sum_congr rfl fun P hP => ?_
    have he := emultiplicity_eq_count_normalizedFactors (hp P hP).irreducible hi
    rw [normalize_eq] at he
    rw [map_pow, Nat.cast_pow, Real.log_pow, multiplicity_eq_of_emultiplicity_eq_some he]
  · intro P hP
    have hn : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (hp P hP).ne_zero
    rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)

/-- Finite contribution of the full different, with residue degrees
absorbed into the logarithms of the absolute norms. -/
theorem log_rootDiscr_by_places (K : Type*) [Field K] [NumberField K] :
    Real.log (rootDiscr K) = ∑ P ∈ differentSupport K,
      multiplicity P (differentIdeal ℤ (𝓞 K)) * Real.log (P.absNorm : ℝ) / finrank ℚ K := by
  rw [log_rootDiscr, ← absNorm_differentIdeal K (𝓞 K),
    log_norm_factorization differentIdeal_ne_bot, sum_div]
  rfl

end SharedLean.CM
