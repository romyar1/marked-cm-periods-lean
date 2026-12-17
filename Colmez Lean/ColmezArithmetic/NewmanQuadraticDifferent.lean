import ColmezArithmetic.NewmanQuadraticNorm
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent

/-!
# The quadratic conductor and the quotient of discriminants

Hilbert's formula in Tau Ceti is applied to both the absolute extension
and the quadratic extension over the maximal real subfield. Neither an
unramifiedness assumption nor a restriction on residue characteristic
is needed.
-/

noncomputable section
open Finset NumberField SharedLean.CM Module IsDedekindDomain
open scoped Classical
namespace Colmez
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {P : Ideal (𝓞 K)}

theorem absolute_different_by_lowerGroup (hp : Prime P) :
    multiplicity P (differentIdeal ℤ (𝓞 K)) =
      ∑ j ∈ range (ramificationCutoff (K ≃ₐ[ℚ] K) P), (Nat.card (lowerGroup (K ≃ₐ[ℚ] K) P j) - 1) := by
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
  have := integer_aut_faithful K
  have he := w.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one (K := ℚ)
  rw [different_rat_integers] at he
  refine he.trans (finsum_eq_sum_of_support_subset _ ?_)
  intro j hj
  rw [Finset.mem_coe, mem_range]
  by_contra! h
  apply hj
  change Nat.card (lowerGroup (K ≃ₐ[ℚ] K) P j) - 1 = 0
  rw [lowerGroup_trivial hp h]
  simp

variable [IsCMField K]
local notation "F" => maximalRealSubfield K

omit [IsGalois ℚ K] in
theorem relative_different_by_lowerGroup (hp : Prime P) :
    multiplicity P (differentIdeal (𝓞 F) (𝓞 K)) =
      ∑ j ∈ range (ramificationCutoff (K ≃ₐ[ℚ] K) P),
        conjugationTerm (conjugation K) (lowerGroup (K ≃ₐ[ℚ] K) P j) := by
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
  have := integer_aut_faithful K
  have he := w.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one (K := F)
  simp_rw [← relative_lower_card]
  refine he.trans (finsum_eq_sum_of_support_subset _ ?_)
  intro j hj
  rw [Finset.mem_coe, mem_range]
  by_contra! h
  apply hj
  change Nat.card (lowerGroup (K ≃ₐ[F] K) P j) - 1 = 0
  rw [relative_lower_card, lowerGroup_trivial hp h, conjugationTerm]
  simp [(conjugation K).nontrivial]

theorem quadratic_local_different (hp : Prime P) :
    (Fintype.card (P.inertia (K ≃ₐ[ℚ] K)) : ℂ) *
        localArtin (K ≃ₐ[ℚ] K) P (quadraticInd (conjugation K)) =
      genus (K ≃ₐ[ℚ] K) * ((multiplicity P (differentIdeal ℤ (𝓞 K)) : ℂ) +
        multiplicity P (differentIdeal (𝓞 F) (𝓞 K))) := by
  rw [localArtin_quadraticInd, absolute_different_by_lowerGroup hp,
    relative_different_by_lowerGroup hp]

/-- The logarithmic Artin conductor is log(|disc K| / |disc K⁺|). -/
theorem quadratic_conductor (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K] :
    conductor K (quadraticInd (conjugation K)) = (quadraticLogDiscr K : ℂ) := by
  rw [conductor_apply, ← quadratic_discriminant_log, ← differentSum_order,
    ← differentSum_relative]
  unfold differentSum
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  dsimp only
  rw [quadratic_local_different (prime_of_mem_differentSupport hQ)]
  ring

end Colmez
