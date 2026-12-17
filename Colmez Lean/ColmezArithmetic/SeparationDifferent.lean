import ColmezArithmetic.SeparationDiscr
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Raising the fixed modulus to absorb an integral element

If n² divides the order of the roots of unity in a number field, then
(n) divides its absolute different. Indeed Φ_{n²}(X) = Φ_n(Xⁿ), whose
derivative is a multiple of n. Applying this with n the absolute norm
of r₀ suffices and introduces no extra primes.
-/

noncomputable section
open NumberField Polynomial IsCyclotomicExtension IntermediateField
open scoped Classical IntermediateField
namespace Colmez

theorem cyclotomic_expand_of_dvd {n m : ℕ} (hn : n ≠ 0) (h : n ∣ m) :
    expand ℤ n (cyclotomic m ℤ) = cyclotomic (m * n) ℤ := by
  induction n using Nat.recOnMul generalizing m with
  | zero => contradiction
  | one => rw [expand_one, mul_one]
  | prime p hp => exact cyclotomic_expand_eq_cyclotomic hp h ℤ
  | mul a b ha hb =>
    have h₁ : a ∣ m := (dvd_mul_right a b).trans h
    have h₂ : b ∣ m := (dvd_mul_left b a).trans h
    rw [expand_mul, hb (right_ne_zero_of_mul hn) h₂,
      ha (left_ne_zero_of_mul hn) (h₁.mul_right b), mul_assoc, mul_comm b a]

/-- The derivative calculation in the cyclotomic field itself. -/
theorem cyclotomic_different_multiple (L : Type*) [Field L] [NumberField L]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n ^ 2} ℚ L] :
    differentIdeal ℤ (𝓞 L) ≤ Ideal.span {(n : 𝓞 L)} := by
  have hz := zeta_spec (n ^ 2) ℚ L
  let z := hz.toInteger
  have hc := conductor_mul_differentIdeal ℤ ℚ L z
    (adjoin_primitive_root_eq_top (A := ℚ) hz)
  have hm : cyclotomic (n ^ 2) ℤ = minpoly ℤ z :=
    (cyclotomic_eq_minpoly hz (NeZero.pos _)).trans (RingOfIntegers.minpoly_coe z)
  have ht : Algebra.adjoin ℤ {z} = ⊤ := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz
  rw [conductor_eq_top_of_adjoin_eq_top ht, Ideal.top_mul, ← hm,
    show cyclotomic (n ^ 2) ℤ = expand ℤ n (cyclotomic n ℤ) by
      rw [cyclotomic_expand_of_dvd (NeZero.ne n) (dvd_refl n), sq],
    derivative_expand, map_mul, map_mul, map_natCast] at hc
  rw [hc, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Transitivity propagates the divisibility to any number field
containing a primitive n²-th root. -/
theorem different_multiple_of_root {E : Type*} [Field E] [NumberField E]
    {n : ℕ} [NeZero n] {ζ : E} (hz : IsPrimitiveRoot ζ (n ^ 2)) :
    differentIdeal ℤ (𝓞 E) ≤ Ideal.span {(n : 𝓞 E)} := by
  let L := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {n ^ 2} ℚ L :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 L) (𝓞 E)]
  apply Ideal.mul_le_right.trans
  have h := Ideal.map_mono (f := algebraMap (𝓞 L) (𝓞 E))
    (cyclotomic_different_multiple L (n := n))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

/-- Choosing a modulus divisible by the square of the absolute norm
ensures (r) divides the different at this and every later stage. -/
theorem stage_different_divisible (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {q : ℕ} [NeZero q]
    [IsCyclotomicExtension {q} F E] (r : 𝓞 F)
    (h : (Algebra.norm ℤ r).natAbs ^ 2 ∣ q) :
    Ideal.span {algebraMap (𝓞 F) (𝓞 E) r} ∣ differentIdeal ℤ (𝓞 E) := by
  let n := (Algebra.norm ℤ r).natAbs
  have hn : NeZero n := ⟨fun he => by
    have h' : n ^ 2 ∣ q := h
    rw [he, zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] at h'
    exact NeZero.ne q h'⟩
  have hz := (zeta_spec q F E).pow (NeZero.pos q) (Nat.div_mul_cancel h).symm
  have hd : differentIdeal ℤ (𝓞 E) ≤ Ideal.span {(n : 𝓞 E)} :=
    different_multiple_of_root (n := n) hz
  rw [Ideal.dvd_iff_le]
  apply hd.trans
  rw [Ideal.span_singleton_le_iff_mem]
  have hr := Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 E))
    (Ideal.absNorm_mem (Ideal.span {r}))
  rw [Ideal.absNorm_span_singleton, map_natCast, Ideal.map_span, Set.image_singleton] at hr
  exact hr

end Colmez
