import ColmezArithmetic.SeparationWindow
import Lib.General.NumberTheory.DiscrAdjoinRootOfUnity
import Lib.General.NumberTheory.TotallyRealBase

/-!
# The different and the root discriminant of a stage field

Transitivity and the cyclotomic derivative place |disc F| q in the
absolute different of F(ζ_q), giving a uniform logarithmic bound.
For the earlier quadratic step a separate derivative calculation
excludes new ramification away from 2 and d.
-/

noncomputable section
open NumberField Module Filter Real
open scoped Classical
namespace Colmez

/-- An integer contained in the absolute different bounds the root
discriminant. -/
theorem rootDiscr_le_of_mem_different (E : Type*) [Field E] [NumberField E]
    {m : ℕ} (hm : 0 < m) (h : (m : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    rootDiscr E ≤ m := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [absNorm_differentIdeal E, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  rw [rootDiscr_def, Int.abs_eq_natAbs, Int.cast_natCast,
    Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity)
      (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := E))), Real.rpow_natCast]
  exact_mod_cast Nat.le_of_dvd (pow_pos hm _) hd

theorem one_le_rootDiscr (E : Type*) [Field E] [NumberField E] : 1 ≤ rootDiscr E := by
  rw [rootDiscr_def, Int.abs_eq_natAbs, Int.cast_natCast]
  apply Real.one_le_rpow _ (by positivity)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero E))

variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- The explicit integer C q in the different, with C = |disc F|. -/
theorem stage_different {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} F E] :
    (((discr F).natAbs * n : ℕ) : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) := by
  have hz := IsCyclotomicExtension.zeta_spec n F E
  let z : 𝓞 E := ⟨_, hz.isIntegral (NeZero.pos n)⟩
  have hd := natCast_mem_differentIdeal_of_pow_eq_one F E (M := n) z
    (RingOfIntegers.ext hz.pow_eq_one) (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz)
  have hF := Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 E))
    (Ideal.absNorm_mem (differentIdeal ℤ (𝓞 F)))
  rw [absNorm_differentIdeal F, map_natCast] at hF
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E),
    Nat.cast_mul, mul_comm]
  exact Ideal.mul_mem_mul hF hd

theorem stage_rootDiscr {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} F E] :
    rootDiscr E ≤ ((discr F).natAbs * n : ℕ) :=
  rootDiscr_le_of_mem_different E
    (Nat.mul_pos (Int.natAbs_pos.mpr (discr_ne_zero F)) (NeZero.pos n)) (stage_different F E)

open Polynomial in
/-- For F = H(√−d), twice d belongs to the relative different. -/
theorem quadratic_step_different {d : ℕ} (z : 𝓞 E) (hz : z ^ 2 = -(d : 𝓞 E))
    (hgen : Algebra.adjoin F {(z : E)} = ⊤) :
    ((2 * d : ℕ) : 𝓞 E) ∈ differentIdeal (𝓞 F) (𝓞 E) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 F) F E z hgen
  have hint : IsIntegral (𝓞 F) z := Algebra.IsIntegral.isIntegral _
  have he : aeval z (X ^ 2 + C (d : 𝓞 F) : (𝓞 F)[X]) = 0 := by simp [hz]
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint he
  have ht := congrArg (fun f : (𝓞 F)[X] => aeval z (derivative f)) hg
  simp only [derivative_X_pow, add_zero, derivative_mul,
    map_add, map_mul, minpoly.aeval, zero_mul, map_natCast, map_pow, aeval_X] at ht
  have h' : ((2 * d : ℕ) : 𝓞 E) = aeval z (derivative (minpoly (𝓞 F) z)) *
      (aeval z g * -z) := by
    rw [← mul_assoc, ← ht]
    norm_num
    linear_combination 2 * hz
  exact h' ▸ Ideal.mul_mem_right _ _ h

/-- Rational primes ramifying after the quadratic step occur in the
old discriminant or divide 2 d. -/
theorem quadratic_step_ramification {d p : ℕ} (z : 𝓞 E)
    (hz : z ^ 2 = -(d : 𝓞 E)) (hgen : Algebra.adjoin F {(z : E)} = ⊤)
    (hp : p.Prime) (hd : p ∣ (discr E).natAbs) :
    p ∣ (discr F).natAbs ∨ p ∣ 2 * d := by
  have h := quadratic_step_different F E z hz hgen
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdiv
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) E (𝓞 E)] at hd
  exact (hp.dvd_mul.mp hd).elim (fun h' => Or.inr (hp.dvd_of_dvd_pow (h'.trans hdiv)))
    (fun h' => Or.inl (hp.dvd_of_dvd_pow h'))

namespace Scales

/-- The fixed field is the only field on which the threshold depends.
The bound holds simultaneously for all realizations of the stage. -/
theorem stage_log_root (F : Type) [Field F] [NumberField F] {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ x : ℕ in atTop, ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
      [IsCyclotomicExtension {q Q x} F E], |log (rootDiscr E)| ≤ 23 * log x := by
  filter_upwards [tendsto_log_x.eventually (eventually_ge_atTop
    (log (discr F).natAbs + log Q + 44 * log 2 + log 243)),
    eventually_ge_atTop 1] with x hlog hx E _ _ _ _
  have : NeZero (q Q x) := ⟨(q_pos hQ x).ne'⟩
  have hF := Int.natAbs_pos.mpr (discr_ne_zero F)
  rw [abs_of_nonneg (log_nonneg (one_le_rootDiscr E))]
  apply (log_le_log (New.rootDiscr_pos E) (stage_rootDiscr F E (n := q Q x))).trans
  rw [Nat.cast_mul, log_mul (by positivity) (Nat.cast_ne_zero.mpr (q_pos hQ x).ne')]
  linarith [log_q_bound hQ (show (1 : ℝ) ≤ x by exact_mod_cast hx)]

end Scales
end Colmez
