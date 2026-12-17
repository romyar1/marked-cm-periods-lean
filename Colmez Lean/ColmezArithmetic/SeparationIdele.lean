import ColmezArithmetic.SeparationPolarization
import ColmezArithmetic.SeparationSplitting

/-!
# The finite idele for the chosen polarizing ideal

Factor D = (r) J conjugate(J) and take the inverse of an adelic
generator of J. This gives both the self-duality valuation formula
and the integral bounds for the idele and its inverse.
-/

noncomputable section
open New NumberField SharedLean.CM IsDedekindDomain.HeightOneSpectrum
open scoped Classical Pointwise nonZeroDivisors
namespace Colmez
variable {E : Type} [Field E] [CMType E]

private theorem multiplicity_conjugate (w : FinPlace E) (J : Ideal (𝓞 E)) :
    multiplicity w.asIdeal ((conjugation E).val • J) = multiplicity (star w).asIdeal J := by
  have hw : (star w).asIdeal = (conjugation E).val • w.asIdeal := by
    ext x
    rw [mem_star_place, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      inv_eq_of_mul_eq_one_left (conjugation E).sq]
    rfl
  apply multiplicity_eq_of_emultiplicity_eq
  rw [emultiplicity_eq_emultiplicity_iff, hw]
  intro k
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, ← smul_pow']
  conv_rhs => rw [← Ideal.pointwise_smul_le_pointwise_smul_iff (a := (conjugation E).val),
    ← mul_smul, (conjugation E).sq, one_smul]

theorem different_factors {r : 𝓞 E} (hr : star r = -r)
    (hd : Ideal.span {r} ∣ differentIdeal ℤ (𝓞 E)) {m : ℕ} (hm : m ≠ 0)
    (h : (m : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (hsep : ∀ p : ℕ, p.Prime → p ∣ m → Separated E p) :
    ∃ J : Ideal (𝓞 E), differentIdeal ℤ (𝓞 E) = Ideal.span {r} * (J * ((conjugation E).val • J)) := by
  obtain ⟨A, he⟩ := hd
  have hne : Ideal.span {r} * A ≠ 0 := he ▸ (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E))
  have hs : (conjugation E).val • A = A := by
    have hh := conjugate_different E
    rw [he, smul_mul', Ideal.smul_closure, Set.smul_set_singleton,
      show (conjugation E).val • r = -r from hr, Ideal.span_singleton_neg] at hh
    exact mul_left_cancel₀ (left_ne_zero_of_mul hne) hh
  rw [he] at h
  obtain ⟨J, hJ⟩ := pair_ideal A (right_ne_zero_of_mul hne) hs fun P hP hp => by
    obtain ⟨p, hpr, hd, ho⟩ := exists_prime_below hP hm (hp (Ideal.mul_le_right h))
    exact hsep p hpr hd P hP ho
  exact ⟨J, he.trans (by rw [hJ])⟩

/-- A generator of the inverse ideal, with both integral bounds. -/
theorem inverse_idele_generator {J : Ideal (𝓞 E)} (hn : J ≠ ⊥) :
    ∃ α : (𝔸f E)ˣ, α⁻¹.val ∈ Ô E ∧ (∀ a ∈ J, a • α.val ∈ Ô E) ∧
      ∀ w : FinPlace E, Valued.v (α.val w) = WithZero.exp (multiplicity w.asIdeal J : ℤ) := by
  obtain ⟨-, -, -, t, ⟨ht, -, -⟩, hv, hm⟩ := exists_reduction_and_idele_generator hn
  refine ⟨t⁻¹, by simpa using ht, (hm _).mpr ?_, fun w => ?_⟩
  · rw [t.mul_inv]
    exact (Ô E).one_mem
  · have hmul : t.val w * t⁻¹.val w = 1 := congrArg (fun y : 𝔸f E => y w) t.mul_inv
    have hval : Valued.v (t.val w) * Valued.v (t⁻¹.val w) = 1 := by rw [← map_mul, hmul, map_one]
    rw [eq_inv_of_mul_eq_one_right hval, hv, WithZero.exp_neg, inv_inv]

/-- The local self-duality valuation, with AxiomMath's valuation sign. -/
theorem self_dual_of_factors {r : 𝓞 E} {J : Ideal (𝓞 E)}
    (he : differentIdeal ℤ (𝓞 E) = Ideal.span {r} * (J * ((conjugation E).val • J)))
    {α : (𝔸f E)ˣ} (hv : ∀ w : FinPlace E,
      Valued.v (α.val w) = WithZero.exp (multiplicity w.asIdeal J : ℤ))
    (w : FinPlace E) :
    Valued.v ((algebraMap E (𝔸f E) (-(r : E)⁻¹) * α.val * star α.val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ) := by
  have hn : Ideal.span {r} * (J * ((conjugation E).val • J)) ≠ 0 :=
    he ▸ (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E))
  have hr : r ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (left_ne_zero_of_mul hn)
  have hj : Valued.v (algebraMap E (𝔸f E) (-(r : E)⁻¹) w) =
      WithZero.exp (multiplicity w.asIdeal (Ideal.span {r}) : ℤ) := by
    change Valued.v (algebraMap E (LocField w) (-(r : E)⁻¹)) = _
    rw [v_algebraMap_eq_valuation, Valuation.map_neg, map_inv₀, RingOfIntegers.coe_eq_algebraMap,
      valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity hr, WithZero.exp_neg, inv_inv]
  rw [finAdele_mul_apply, finAdele_mul_apply, map_mul, map_mul, hj, hv, v_star_apply, hv, he,
    multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime hn),
    multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime (right_ne_zero_of_mul hn)),
    multiplicity_conjugate, ← WithZero.exp_add, ← WithZero.exp_add, Nat.cast_add, Nat.cast_add,
    add_assoc]

end Colmez
