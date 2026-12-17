import ColmezArithmetic.Different
import TauCeti.RingTheory.Ideal.RamificationGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# From Hilbert's different formula to the integral projection theorem

The lower groups in Tau Ceti agree with the powers-of-prime filtration
used in the local conductor. Their cardinalities account for every factor
of the different in the full-axis computation.
-/
noncomputable section
open IsDedekindDomain Finset NumberField New.Colmez SharedLean.CM
open scoped Classical
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "G" => (K ≃ₐ[ℚ] K)

private theorem count_nonidentity {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ) :
    (∑ h : H, if h.val ∈ (univ : Finset Γ).erase 1 then 1 else 0 : ℕ) =
      Nat.card H - 1 := by
  rw [← card_filter, Nat.card_eq_fintype_card, ← card_univ, ← card_erase_of_mem (mem_univ (1 : H))]
  congr 1
  ext h
  simp

omit [IsGalois ℚ K] in
theorem action_product_exponent {Γ : Type*} [Group Γ] [Fintype Γ]
    [MulSemiringAction Γ (𝓞 K)] [FaithfulSMul Γ (𝓞 K)] {P : Ideal (𝓞 K)} (hp : Prime P) :
    emultiplicity P (eigenProd (MulSemiringAction.toRingHom Γ (𝓞 K)) 1) =
      ↑(∑ᶠ j : ℕ, (Nat.card (P.ramificationGroup Γ j) - 1)) := by
  rw [eigenProd, Finset.emultiplicity_prod hp]
  have hf (g : Γ) (hg : g ∈ univ.erase (1 : Γ)) :=
    (FiniteMultiplicity.of_prime_left hp
      (conjugateDifference_ne_bot (mem_erase.mp hg).1 (𝓞 K))).emultiplicity_eq_multiplicity
  simp only [actionFamily_difference]
  rw [sum_congr rfl hf, ← Nat.cast_sum, sum_breaks hp _ (notMem_erase _ _)]
  have he (j : ℕ) : P.ramificationGroup Γ j = lowerGroup Γ P j :=
    Ideal.ramificationGroup_def P j
  simp_rw [he]
  rw [finsum_eq_sum_of_support_subset _ (s := range (ramificationCutoff Γ P)) ?_]
  · exact congrArg _ (sum_congr rfl fun _ _ => count_nonidentity _)
  · intro j hj
    rw [mem_coe, mem_range]
    by_contra! h
    exact hj (by simp [lowerGroup_trivial hp h])

omit [IsGalois ℚ K] in
theorem full_product_exponent {P : Ideal (𝓞 K)} (hp : Prime P) :
    emultiplicity P (eigenProd (integerFamily K) 1) =
      ↑(∑ᶠ j : ℕ, (Nat.card (P.ramificationGroup G j) - 1)) := by
  let _ := integer_aut_faithful K
  exact action_product_exponent hp

theorem full_product_of_hilbert
    (hh : ∀ w : HeightOneSpectrum (𝓞 K), multiplicity w.asIdeal (differentIdeal (𝓞 ℚ) (𝓞 K)) =
      ∑ᶠ j : ℕ, (Nat.card (w.asIdeal.ramificationGroup G j) - 1)) :
    FullProduct (integerFamily K) 1 := by
  let _ := integer_aut_faithful K
  refine le_antisymm ?_ (prod_diffIdeal_le_eigenIdeal _ _ _)
  rw [full_axis_eq_different]
  intro x hx
  refine mem_of_forall_emultiplicity_le (eigenProd_ne_bot actionFamily_injective (1 : G))
    fun P hP hP0 => ?_
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, hP, hP0⟩
  have h := hh w
  rw [TauCeti.differentIdeal_ringOfIntegers_rat_eq_int] at h
  rw [full_product_exponent (Ideal.prime_of_isPrime hP0 hP), ← h,
    ← (Ideal.finiteMultiplicity hP.ne_top differentIdeal_ne_bot).emultiplicity_eq_multiplicity]
  exact emultiplicity_le_emultiplicity_of_dvd_right (Ideal.dvd_span_singleton.mpr hx)

/-- The full product identity for every Galois number field, with the
complete wild contribution supplied by Tau Ceti's Hilbert formula. -/
theorem integer_full_product (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    FullProduct (integerFamily K) 1 :=
  full_product_of_hilbert fun w =>
    w.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one (K := ℚ)

end Colmez
