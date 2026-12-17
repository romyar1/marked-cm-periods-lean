import ColmezArithmetic.SeparationField
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Clearing the prime part by a class-number power

A fixed-prime similitude only needs a multiplier of positive valuation.
This allows the selected prime part to be principalized directly.
-/

noncomputable section
namespace Colmez.Local.Fixed

open NumberField
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem class_power (I : Ideal (𝓞 F)) (hI : I ≠ 0) :
    ∃ z : 𝓞 F, I ^ classNumber F = Ideal.span {z} := by
  have h := mem_nonZeroDivisors_of_ne_zero hI
  have : (I ^ classNumber F).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem h _)]
    change ClassGroup.mk0 ((⟨I,h⟩ : (Ideal (𝓞 F))⁰) ^ classNumber F) = 1
    rw [map_pow]
    rw [classNumber, pow_card_eq_one]
  exact Submodule.IsPrincipal.principal _

/-- Factor x^h into an element generating a power of P and an
element away from P. All other prime support goes into the latter. -/
theorem prime_part {P : Ideal (𝓞 F)} (hP : P.IsPrime) (hne : P ≠ ⊥)
    {x : 𝓞 F} (hx : x ≠ 0) :
    ∃ (e : ℕ) (z y : 𝓞 F), P ^ e = Ideal.span {z} ∧ z * y = x ^ classNumber F ∧ y ∉ P := by
  let I := Ideal.span {x}
  let e := multiplicity P I
  have hi : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have hp := Ideal.prime_of_isPrime hne hP
  obtain ⟨J,hJ⟩ : P ^ e ∣ I := pow_multiplicity_dvd P I
  have hn : ¬P ∣ J := by
    rintro ⟨T,rfl⟩
    apply (Ideal.finiteMultiplicity hP.ne_top hi).not_pow_dvd_of_multiplicity_lt
      (Nat.lt_succ_self e)
    exact ⟨T, by rw [pow_succ, mul_assoc]; exact hJ⟩
  obtain ⟨z,hz⟩ := class_power (P ^ e) (pow_ne_zero e hp.ne_zero)
  have hc : Ideal.span {x ^ classNumber F} = Ideal.span {z} * J ^ classNumber F := by
    rw [← Ideal.span_singleton_pow]
    change I ^ classNumber F = _
    rw [hJ, mul_pow, hz]
  have hz' : z ∣ x ^ classNumber F := by
    apply Ideal.mem_span_singleton.mp
    rw [← Ideal.span_singleton_le_iff_mem, hc]
    exact Ideal.mul_le_left
  obtain ⟨y,hy⟩ := hz'
  refine ⟨e * classNumber F, z, y, by rw [pow_mul,hz], hy.symm, ?_⟩
  have he : Ideal.span {y} = J ^ classNumber F := by
    rw [hy, ← Ideal.span_singleton_mul_span_singleton] at hc
    exact mul_left_cancel₀ (by rw [← hz]; exact pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)) hc
  intro h
  apply hn
  apply hp.dvd_of_dvd_pow (n := classNumber F)
  rw [← he, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact h

end Colmez.Local.Fixed
