import ColmezArithmetic.SeparationPrime
import ColmezArithmetic.NewmanCyclotomic

/-!
# Separation in CM fields

An integral element whose relative norm is divisible by p and whose
trace is a unit modulo p excludes every conjugation-stable prime over p.
We use this test in the three quadratic subfields of the bottom field.
-/

noncomputable section
open NumberField SharedLean.CM
open scoped Classical Pointwise
namespace Colmez

/-- No prime over p is fixed by complex conjugation. -/
def Separated (K : Type*) [Field K] [NumberField K] [IsCMField K] (p : ℕ) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver (Ideal.span {(p : ℤ)}) →
    (conjugation K).val • P ≠ P

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {p : ℕ}

theorem separated_of_norm_trace (x : 𝓞 K) {a b : ℤ}
    (hn : x * ((conjugation K).val • x) = ↑a)
    (ht : x + ((conjugation K).val • x) = ↑b)
    (ha : (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) : Separated K p := by
  intro P hP hover he
  have hmem (n : ℤ) : (n : 𝓞 K) ∈ P ↔ (p : ℤ) ∣ n := by
    have h : n ∈ P.under ℤ ↔ (p : ℤ) ∣ n := by
      rw [← hover.over, Ideal.mem_span_singleton]
    simpa [Ideal.mem_under] using h
  have hc {y : 𝓞 K} (hy : y ∈ P) : (conjugation K).val • y ∈ P :=
    he ▸ Ideal.smul_mem_pointwise_smul _ y P hy
  apply hb
  rw [← hmem, ← ht]
  rcases hP.mem_or_mem (hn.symm ▸ (hmem a).mpr ha) with h | h
  · exact P.add_mem h (hc h)
  · have h' := hc h
    rw [← mul_smul, (conjugation K).sq, one_smul] at h'
    exact P.add_mem h' h

theorem conjugation_imaginary_sqrt {z : K} {d : ℕ} (hd : 0 < d)
    (hz : z ^ 2 = -(d : K)) : (conjugation K).val z = -z := by
  have he : ((conjugation K).val z) ^ 2 = z ^ 2 := by
    rw [← map_pow, hz, map_neg, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · let τ : K →+* ℂ := Classical.choice inferInstance
    have hconj := IsCMField.complexEmbedding_complexConj K τ z
    change IsCMField.complexConj K z = z at h
    rw [h] at hconj
    have him := congrArg Complex.im hconj
    rw [Complex.conj_im] at him
    have hi : (τ z).im = 0 := by linarith
    have hτ := congrArg (fun u => (τ u).re) hz
    simp only [map_mul, sq, Complex.mul_re, hi, map_neg, map_natCast, Complex.neg_re,
      Complex.natCast_re] at hτ
    nlinarith [sq_nonneg (τ z).re, show (0 : ℝ) < d by exact_mod_cast hd]
  · exact h

/-- Separation by a nonzero square root of −d at an odd prime. -/
theorem separated_of_sqrt {z : K} {d a : ℕ} (hd : 0 < d)
    (hz : z ^ 2 = -(d : K)) (ha : p ∣ d + a ^ 2) (hna : ¬ p ∣ 2 * a) :
    Separated K p := by
  let x : 𝓞 K := ⟨z - a, (IsIntegral.of_pow (by decide : 0 < 2)
    (show IsIntegral ℤ (z ^ 2) by rw [hz]; exact (isIntegral_natCast d).neg)).sub
      (isIntegral_natCast a)⟩
  have hc := conjugation_imaginary_sqrt hd hz
  refine separated_of_norm_trace x (a := (↑(d + a ^ 2) : ℤ)) (b := -(↑(2 * a) : ℤ))
    ?_ ?_ (Int.natCast_dvd_natCast.mpr ha) ?_
  · apply RingOfIntegers.ext
    change (z - a) * (conjugation K).val (z - a) = ((↑(d + a ^ 2) : ℤ) : K)
    rw [map_sub, map_natCast, hc]
    push_cast
    linear_combination -hz
  · rw [Int.cast_neg]
    apply RingOfIntegers.ext
    change (z - a) + (conjugation K).val (z - a) = ((-(↑(2 * a) : ℤ)) : K)
    rw [map_sub, map_natCast, hc]
    push_cast
    ring
  · rwa [dvd_neg, Int.natCast_dvd_natCast]

omit [IsCMField K] in
open Polynomial in
theorem dyadic_integral {z : K} (hz : z ^ 2 = -7) :
    IsIntegral ℤ ((1 + z) / 2) := by
  refine ⟨X ^ 2 - (X - C 2), monic_X_pow_sub ?_, ?_⟩
  · rw [degree_X_sub_C]
    norm_num
  · simp
    linear_combination hz / 4

/-- The element (1 + √−7)/2 has norm 2 and trace 1. -/
theorem separated_two {z : K} (hz : z ^ 2 = -7) : Separated K 2 := by
  let x : 𝓞 K := ⟨(1 + z) / 2, dyadic_integral hz⟩
  have hc := conjugation_imaginary_sqrt (by decide : 0 < 7) (z := z) (by norm_num; exact hz)
  refine separated_of_norm_trace x (a := 2) (b := 1) ?_ ?_ (by decide) (by decide)
  · apply RingOfIntegers.ext
    change ((1 + z) / 2) * (conjugation K).val ((1 + z) / 2) = ((2 : ℤ) : K)
    rw [map_div₀, map_add, map_one, map_ofNat, hc]
    push_cast
    linear_combination -hz / 4
  · apply RingOfIntegers.ext
    change ((1 + z) / 2) + (conjugation K).val ((1 + z) / 2) = ((1 : ℤ) : K)
    rw [map_div₀, map_add, map_one, map_ofNat, hc]
    push_cast
    ring

/-- A single auxiliary prime works in every CM overfield containing
i, √−7 and √−d. The finite set S may include all previously ramified
primes and all prime divisors of an integral norm. -/
theorem exists_separating_extension_prime (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (B : ℕ) :
    ∃ d : ℕ, B < d ∧ d.Prime ∧ d ≡ 1 [MOD 4] ∧
      ∀ (F : Type*) [Field F] [NumberField F] [IsCMField F] (i z w : F),
        i ^ 2 = -1 → z ^ 2 = -7 → w ^ 2 = -(d : F) →
        ∀ p ∈ insert d S, Separated F p := by
  obtain ⟨d, hd, hd', he, hs⟩ := exists_separating_prime S hS B
  refine ⟨d, hd, hd', he, ?_⟩
  intro F _ _ _ i z w hi hz hw p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · obtain ⟨a, ha, hna⟩ := separating_prime_gaussian hd' he
    exact separated_of_sqrt (by decide : 0 < 1) (z := i) (by simpa using hi) ha hna
  by_cases h : p = 2
  · exact h.symm ▸ separated_two hz
  apply separated_of_sqrt hd'.pos hw (a := 1)
  · simpa using hs p hp h
  · rw [mul_one]
    exact fun hdiv => h ((Nat.prime_dvd_prime_iff_eq (hS p hp) Nat.prime_two).mp hdiv)

/-- Naturality of the CM involution on integral elements in a tower. -/
theorem conjugation_on_integers {F : Type*} [Field F] [NumberField F] [IsCMField F]
    [Algebra F K] (x : 𝓞 F) :
    algebraMap (𝓞 F) (𝓞 K) ((conjugation F).val • x) =
      (conjugation K).val • (algebraMap (𝓞 F) (𝓞 K) x) := by
  let τ : K →+* ℂ := Classical.choice inferInstance
  apply RingOfIntegers.ext
  apply τ.injective
  change (τ.comp (algebraMap F K)) (IsCMField.complexConj F (x : F)) =
    τ (IsCMField.complexConj K (algebraMap F K (x : F)))
  rw [IsCMField.complexEmbedding_complexConj, IsCMField.complexEmbedding_complexConj]
  rfl

/-- Separation passes to every CM overfield by contraction of primes. -/
theorem Separated.overfield {F : Type*} [Field F] [NumberField F] [IsCMField F]
    [Algebra F K] (h : Separated F p) : Separated K p := by
  intro P hP hover he
  apply h (P.under (𝓞 F)) (Ideal.IsPrime.under _ P)
    ⟨by rw [Ideal.under_under]; exact hover.over⟩
  apply Ideal.ext
  intro x
  have hF : (conjugation F).val⁻¹ = (conjugation F).val :=
    inv_eq_of_mul_eq_one_left (conjugation F).sq
  have hK : (conjugation K).val⁻¹ = (conjugation K).val :=
    inv_eq_of_mul_eq_one_left (conjugation K).sq
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hF, Ideal.mem_under, Ideal.mem_under,
    conjugation_on_integers, ← hK, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, he]

end Colmez
