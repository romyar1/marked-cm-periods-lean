import SharedLean.CM.DifferentSum
import Mathlib.Analysis.Complex.Basic

/-!
# Logarithmic norms of finite systems of ideals

An equality of weighted prime valuations may have complex coefficients.
It gives the corresponding equality of logarithmic absolute norms.
-/
noncomputable section
open NumberField Finset UniqueFactorizationMonoid
open scoped Classical
namespace SharedLean.CM
variable {K : Type*} [Field K] [NumberField K]

theorem log_norm_on {I : Ideal (𝓞 K)} (hi : I ≠ ⊥)
    {S : Finset (Ideal (𝓞 K))} (hp : ∀ P ∈ S, Prime P)
    (hs : (normalizedFactors I).toFinset ⊆ S) :
    (Real.log (I.absNorm : ℝ) : ℂ) =
      ∑ P ∈ S, (multiplicity P I : ℂ) * Real.log (P.absNorm : ℝ) := by
  rw [log_norm_factorization hi]
  push_cast
  apply sum_subset hs
  intro P hP he
  have hn : ¬ P ∣ I := fun h => he (Multiset.mem_toFinset.mpr
    ((Ideal.mem_normalizedFactors_iff hi).mpr ⟨Ideal.isPrime_of_prime (hp P hP),
      Ideal.dvd_iff_le.mp h⟩))
  have he : multiplicity P I = 0 := multiplicity_eq_of_emultiplicity_eq_some
    (by rw [Nat.cast_zero]; exact emultiplicity_eq_zero.mpr hn)
  rw [he, Nat.cast_zero, zero_mul]

theorem log_norm_linear {ι : Type*} (s : Finset ι) (I : ι → Ideal (𝓞 K)) (a : ι → ℂ)
    (hi : ∀ i ∈ s, I i ≠ ⊥) {J : Ideal (𝓞 K)} (hj : J ≠ ⊥)
    (he : ∀ P : Ideal (𝓞 K), Prime P →
      ∑ i ∈ s, a i * multiplicity P (I i) = (multiplicity P J : ℂ)) :
    ∑ i ∈ s, a i * (Real.log ((I i).absNorm : ℝ) : ℂ) = (Real.log (J.absNorm : ℝ) : ℂ) := by
  let S := (normalizedFactors J).toFinset ∪ s.biUnion (fun i => (normalizedFactors (I i)).toFinset)
  have hp (P : Ideal (𝓞 K)) (h : P ∈ S) : Prime P := by
    rcases mem_union.mp h with h | h
    · exact prime_of_normalized_factor _ (Multiset.mem_toFinset.mp h)
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hi)
  have hs (i : ι) (h : i ∈ s) : (normalizedFactors (I i)).toFinset ⊆ S :=
    fun _ hP => mem_union_right _ (mem_biUnion.mpr ⟨i,h,hP⟩)
  calc
    _ = ∑ i ∈ s, ∑ P ∈ S, a i * (multiplicity P (I i) : ℂ) * Real.log (P.absNorm : ℝ) := by
      refine sum_congr rfl fun i h => ?_
      rw [log_norm_on (hi i h) hp (hs i h), mul_sum]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm, log_norm_on hj hp (subset_union_left)]
      exact sum_congr rfl fun P hP => by rw [← sum_mul, he P (hp P hP)]

end SharedLean.CM
