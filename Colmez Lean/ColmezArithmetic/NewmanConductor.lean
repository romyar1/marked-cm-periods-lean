import ColmezArithmetic.NewmanPlaces

/-!
# Regrouping the logarithmic conductor by rational primes

The different supplies a finite support. On class functions the sum
of ideal contributions above p is the local Artin conductor at the
chosen Frobenius place multiplied by log p.
-/

noncomputable section
open Finset NumberField SharedLean.CM Module
open scoped Classical Pointwise
namespace Colmez
variable {K : Type*} [Field K] [NumberField K]

def primeBelow (P : Ideal (𝓞 K)) : ℕ := (P.under ℤ).absNorm

def conductorPrimes (K : Type*) [Field K] [NumberField K] : Finset ℕ :=
  (differentSupport K).image primeBelow

theorem prime_of_mem_conductorPrimes {p : ℕ} (hp : p ∈ conductorPrimes K) : p.Prime := by
  obtain ⟨P, hP, rfl⟩ := mem_image.mp hp
  have h := prime_of_mem_differentSupport hP
  have := Ideal.isPrime_of_prime h
  have : NeZero P := ⟨h.ne_zero⟩
  exact Nat.absNorm_under_prime P

private def placeWeight (P : Ideal (𝓞 K)) : ℂ :=
  (Fintype.card (P.inertia (K ≃ₐ[ℚ] K)) : ℂ) * Real.log (P.absNorm : ℝ) / finrank ℚ K

variable [IsGalois ℚ K] {p : ℕ} {P : Ideal (𝓞 K)}

private theorem PrimeLift.weight_eq (v : PrimeLift K p) (hp : p.Prime) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] : placeWeight P = placeWeight v.ideal := by
  have := v.over
  have := v.prime
  have hi := Nat.prime_iff_prime_int.mp hp
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hn
  have := Ring.HasFiniteQuotients.finiteQuotient hn
  have he : P.inertiaDeg ℤ = v.ideal.inertiaDeg ℤ :=
    (Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P (K ≃ₐ[ℚ] K)).symm.trans
      (Ideal.inertiaDegIn_eq_inertiaDeg _ _ (K ≃ₐ[ℚ] K))
  have hN : P.absNorm = v.ideal.absNorm := by
    rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ), ← Ideal.natAbs_pow_inertiaDeg (p : ℤ) v.ideal, he]
  simp only [placeWeight, hN, ← Nat.card_eq_fintype_card,
    Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)})]

theorem PrimeLift.sum_places (v : PrimeLift K p) (hp : p.Prime)
    {u : (K ≃ₐ[ℚ] K) → ℂ} (hu : IsClass u) :
    (∑ P ∈ differentSupport K with primeBelow P = p,
      ((Fintype.card (P.inertia (K ≃ₐ[ℚ] K)) : ℂ) *
        Real.log (P.absNorm : ℝ) / finrank ℚ K) * localArtin (K ≃ₐ[ℚ] K) P u) =
      (Real.log p : ℂ) * localArtin (K ≃ₐ[ℚ] K) v.ideal u := by
  let q := Ideal.span {(p : ℤ)}
  let S := IsDedekindDomain.primesOverFinset q (𝓞 K)
  let T := (differentSupport K).filter fun P => primeBelow P = p
  have hi := Nat.prime_iff_prime_int.mp hp
  have hn : q ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have : q.IsMaximal := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hn
  have hm (P : Ideal (𝓞 K)) : P ∈ S ↔ P.IsPrime ∧ P.LiesOver q :=
    IsDedekindDomain.mem_primesOverFinset_iff hn _
  have hsub : T ⊆ S := by
    intro P hP
    obtain ⟨hP, hPp⟩ := mem_filter.mp hP
    refine (hm P).mpr ⟨Ideal.isPrime_of_prime (prime_of_mem_differentSupport hP), ?_⟩
    rw [Ideal.liesOver_iff]
    exact (congrArg (fun y : ℕ => Ideal.span {(y : ℤ)}) hPp.symm).trans
      (Int.ideal_span_absNorm_eq_self _)
  change (∑ P ∈ T, placeWeight P * localArtin (K ≃ₐ[ℚ] K) P u) = _
  calc
    _ = ∑ P ∈ S, placeWeight P * localArtin (K ≃ₐ[ℚ] K) P u := by
      apply sum_subset hsub
      intro P hP ht
      obtain ⟨hprime, hover⟩ := (hm P).mp hP
      have hb : primeBelow P = p := by
        rw [primeBelow, ← Ideal.LiesOver.over (p := q)]
        simp [q]
      have hnot : P ∉ differentSupport K := fun h => ht (mem_filter.mpr ⟨h, hb⟩)
      rw [localArtin_outside_different hp hnot, mul_zero]
    _ = ∑ _P ∈ S, placeWeight v.ideal * localArtin (K ≃ₐ[ℚ] K) v.ideal u := by
      refine sum_congr rfl fun P hP => ?_
      obtain ⟨hprime, hover⟩ := (hm P).mp hP
      rw [v.weight_eq hp, v.local_eq hp hu]
    _ = _ := by
      have hc : S.card = (q.primesOver (𝓞 K)).ncard := by
        rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hn]
      rw [sum_const, nsmul_eq_mul, hc, ← mul_assoc]
      exact congrArg (· * localArtin (K ≃ₐ[ℚ] K) v.ideal u) (v.weight hp)

/-- The rational-prime form of the logarithmic Artin conductor. -/
def rationalConductor (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    Functional (K ≃ₐ[ℚ] K) :=
  ∑ p ∈ conductorPrimes K, if hp : p.Prime then
    (Real.log p : ℂ) • localArtin (K ≃ₐ[ℚ] K) (arithmeticLift K hp).ideal else 0

theorem conductor_eq_rationalConductor {u : (K ≃ₐ[ℚ] K) → ℂ} (hu : IsClass u) :
    conductor K u = rationalConductor K u := by
  rw [conductor, rationalConductor, LinearMap.sum_apply, LinearMap.sum_apply]
  have hf : ∀ P ∈ differentSupport K, primeBelow P ∈ conductorPrimes K :=
    fun P hP => mem_image_of_mem _ hP
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun p hp => ?_
  have hpp := prime_of_mem_conductorPrimes hp
  rw [dite_eq_left hpp]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  exact (arithmeticLift K hpp).sum_places hpp hu

/-- The completed equation may be supplied with the conductor computed
at one place above each rational prime. -/
theorem OddArtinInputs.of_rationalConductor {c : Conjugation (K ≃ₐ[ℚ] K)}
    {Z : ℂ → Functional (K ≃ₐ[ℚ] K)}
    (h : OddArtinInputs c (arithmeticData_normalizes K) Z (rationalConductor K)) :
    OddArtinInputs c (arithmeticData_normalizes K) Z (conductor K) := by
  intro n ρ hi ho
  obtain ⟨L, M, ε, hL, hε, he, hM⟩ := h n ρ hi ho
  refine ⟨L, M, ε, hL, hε, ?_, hM⟩
  rw [conductor_eq_rationalConductor (u := ρ.character) (fun s g => ρ.char_conj g s)]
  exact he

end Colmez
