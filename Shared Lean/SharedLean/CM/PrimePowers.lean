import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Simultaneous reduction at the prime divisors of an ideal

The length of the list of factors, plus one, is a uniform exponent.
The result includes the unit ideal and its empty family of primes.
-/
noncomputable section
open Finset UniqueFactorizationMonoid
open scoped Classical
namespace SharedLean.CM
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {I : Ideal R}

abbrev primeDivisors (I : Ideal R) := (normalizedFactors I).toFinset

theorem primeDivisor_maximal (hi : I ≠ ⊥) {P : Ideal R} (hp : P ∈ primeDivisors I) :
    P.IsMaximal ∧ P ≠ ⊥ := by
  obtain ⟨h,h'⟩ := (Ideal.mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp hp)
  have hn : P ≠ ⊥ := ne_bot_of_le_ne_bot hi h'
  exact ⟨h.isMaximal hn,hn⟩

theorem primeDivisors_coprime (hi : I ≠ ⊥) (n : ℕ) :
    Pairwise (fun w w' : ↥(primeDivisors I) => IsCoprime (w.val ^ n) (w'.val ^ n)) := by
  intro w w' he
  exact IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr
    ((primeDivisor_maximal hi w.prop).1.coprime_of_ne (primeDivisor_maximal hi w'.prop).1
      (mt Subtype.ext he)))

theorem primeDivisors_bound (hi : I ≠ ⊥) :
    ∃ n : ℕ, 1 ≤ n ∧ (⨅ w : ↥(primeDivisors I), w.val ^ n) ≤ I := by
  let s := normalizedFactors I
  refine ⟨s.card + 1, Nat.succ_pos _, ?_⟩
  have he : I = ∏ P ∈ primeDivisors I, P ^ s.count P :=
    (Ideal.prod_normalizedFactors_eq_self hi).symm.trans (Finset.prod_multiset_count _)
  refine Ideal.dvd_iff_le.mp ?_
  conv_lhs => rw [he]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro P hp Q hq hne
    exact IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr
      ((primeDivisor_maximal hi hp).1.coprime_of_ne (primeDivisor_maximal hi hq).1 hne))
  · intro P hp
    refine (pow_dvd_pow _ (show s.count P ≤ s.card + 1 from
      (Multiset.count_le_card _ _).trans (Nat.le_succ _))).trans ?_
    exact Ideal.dvd_iff_le.mpr (iInf_le (fun w : ↥(primeDivisors I) => w.val ^ (s.card + 1))
      ⟨P,hp⟩)

end SharedLean.CM
