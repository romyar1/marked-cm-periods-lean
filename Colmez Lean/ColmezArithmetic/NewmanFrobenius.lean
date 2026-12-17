import ColmezArithmetic.NewmanCompleted
import Colmez.FiniteComparison
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Arithmetic Frobenius and the normalization of each finite place

For a finite Galois number field we choose a prime above each rational
prime and an actual lift of arithmetic Frobenius. The order of inertia
times the residue degree times the size of the orbit is the global
degree. This accounts for the normalization in the conductor sum.
-/

noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Pointwise

namespace Colmez
variable (K : Type*) [Field K] [NumberField K]

/-- A choice of a prime above p and of an arithmetic Frobenius lift. -/
structure PrimeLift (p : ℕ) where
  ideal : Ideal (𝓞 K)
  prime : ideal.IsPrime
  over : ideal.LiesOver (Ideal.span {(p : ℤ)})
  frob : K ≃ₐ[ℚ] K
  arith : IsArithFrobAt ℤ frob ideal

variable [IsGalois ℚ K]

theorem primeLift_nonempty {p : ℕ} (hp : p.Prime) : Nonempty (PrimeLift K p) := by
  have h := Nat.prime_iff_prime_int.mp hp
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime h).isMaximal hn
  obtain ⟨P, hP, hPp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {(p : ℤ)})
  have := Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot hn P)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) P
  exact ⟨P, hP.isPrime, hPp, σ, hσ⟩

def arithmeticLift {p : ℕ} (hp : p.Prime) : PrimeLift K p :=
  Classical.choice (primeLift_nonempty K hp)

/-- Total convention away from primes: those values disappear after
multiplication by the von Mangoldt function. -/
def arithmeticData : FrobeniusData (K ≃ₐ[ℚ] K) where
  inertia p := if hp : p.Prime then (arithmeticLift K hp).ideal.inertia (K ≃ₐ[ℚ] K) else ⊥
  frobenius p := if hp : p.Prime then (arithmeticLift K hp).frob else 1

variable {K} {p : ℕ}

omit [IsGalois ℚ K] in
theorem PrimeLift.normalizes (v : PrimeLift K p) :
    v.frob ∈ Subgroup.normalizer (v.ideal.inertia (K ≃ₐ[ℚ] K) : Set (K ≃ₐ[ℚ] K)) := by
  have := v.prime
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← Ideal.inertia_smul,
    MulAction.mem_stabilizer_iff.mp (IsArithFrobAt.mem_stabilizer v.arith)]

omit [IsGalois ℚ K] in
theorem PrimeLift.frob_mod (v : PrimeLift K p) (x : 𝓞 K) :
    v.frob • x - x ^ p ∈ v.ideal := by
  have := v.over
  have hc : Nat.card (ℤ ⧸ v.ideal.under ℤ) = p := by
    rw [← Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}), ← Ideal.absNorm_eq_natCard,
      Ideal.absNorm_span_natCast]
    simp
  have h := v.arith x
  rw [hc] at h
  exact h

theorem arithmeticData_normalizes (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    (arithmeticData K).Normalizes := by
  intro p hp
  simpa [arithmeticData, hp] using (arithmeticLift K hp).normalizes

theorem PrimeLift.degree (v : PrimeLift K p) (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard *
        Fintype.card (v.ideal.inertia (K ≃ₐ[ℚ] K)) * v.ideal.inertiaDeg ℤ = finrank ℚ K := by
  have := v.over
  have := v.prime
  have hi := Nat.prime_iff_prime_int.mp hp
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hn
  have := Ring.HasFiniteQuotients.finiteQuotient hn
  rw [← Nat.card_eq_fintype_card, Ideal.ncard_primesOver_mul_card_inertia_mul_finrank,
    IsGalois.card_aut_eq_finrank]

theorem PrimeLift.weight (v : PrimeLift K p) (hp : p.Prime) :
    (((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard : ℂ) *
      ((Fintype.card (v.ideal.inertia (K ≃ₐ[ℚ] K)) : ℂ) *
        Real.log (v.ideal.absNorm : ℝ) / finrank ℚ K) = Real.log p := by
  have := v.over
  have := v.prime
  have hn : v.ideal.absNorm = p ^ v.ideal.inertiaDeg ℤ := by
    simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) v.ideal).symm
  have hd : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have he := congrArg (Nat.cast : ℕ → ℂ) (v.degree hp)
  rw [hn, Nat.cast_pow, Real.log_pow]
  push_cast at he ⊢
  field_simp
  linear_combination Complex.log (p : ℂ) * he

open scoped Real

/-- This deduction allows a separate auxiliary CM field for each fixed
type and imposes no common speed of convergence over the set of types. -/
theorem period_from_arithmetic {K : Type} [Field K] [NumberField K] [IsCMField K]
    [IsGalois ℚ K] (τ : K →ₐ[ℚ] ℂ)
    (P : Functional (K ≃ₐ[ℚ] K)) (Z : ℂ → Functional (K ≃ₐ[ℚ] K)) (H : Heights)
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : OddArtinInputs (conjugation K) (arithmeticData_normalizes K) Z (conductor K))
    (hc : InducedComparison τ P (conductor K) H)
    (h : (conjugation K).CMType → ℂ)
    (hcol : ∀ S : (conjugation K).CMType,
      h S - genus (K ≃ₐ[ℚ] K) * Real.log (2 * π) / 2 =
        -P (total S.val) - conductor K (total S.val) / 2)
    (hyz : (∑ S, h S) / (Fintype.card (conjugation K).CMType : ℂ) =
      -Z 0 (quadraticInd (conjugation K)) / 2 - conductor K (quadraticInd (conjugation K)) / 4)
    (images : ∀ Φ : EmbeddingType K, τ ∈ Φ.val → ∃ F : Overfield τ,
      Nonempty (ImageSequence (F.height H Φ) (rootDiscr F.L)
        ((arithmeticData K).beta (typeEquiv K τ Φ).val (1 : K ≃ₐ[ℚ] K)))) :
    PeriodFormula (conjugation K) P (Z 0) := by
  exact period_from_odd_artin τ P (conductor K) Z H (arithmeticData K) hp hz
    (conductor_one K) (arithmeticData_normalizes K) artin hc h hcol hyz images

end Colmez
