import ColmezArithmetic.LineCoefficient
import Lib.General.NumberTheory.TotallyRealBase

/-!
# The von Mangoldt coefficients of the inducing character

Regroup the prime-power calculation by absolute norm. The result
uses the finite-place convention of Axiom Math's ray-class series
and retains both real and imaginary parts of the character.
-/
noncomputable section
open New NumberField Finset IsDedekindDomain IntermediateField ArithmeticFunction
open scoped Classical
namespace Colmez
variable {F : Type} [Field F] [NumberField F]

def placeWeight (ψ : Ideal (𝓞 F) → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    ∑ w ∈ finPlacesAbove F n.minFac, if ∃ j : ℕ, j ≠ 0 ∧ w.q ^ j = n then
      ψ w.asIdeal ^ (Nat.log w.q n) * (Real.log w.q : ℂ) else 0

theorem sum_finite_places {p : ℕ} (hp : p.Prime) (f : Ideal (𝓞 F) → ℂ) :
    ∑ w ∈ finPlacesAbove F p, f w.asIdeal =
      ∑ w ∈ primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F), f w := by
  have hi := Nat.prime_iff_prime_int.mp hp
  have hb : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hb
  refine sum_bij (fun w _ => w.asIdeal) ?_ (fun _ _ _ _ h => HeightOneSpectrum.ext h) ?_
    (fun _ _ => rfl)
  · intro w hw
    refine (mem_primesOverFinset_iff hb _).mpr ⟨w.isPrime, ?_⟩
    apply (Ideal.liesOver_span_iff w.isPrime.ne_top hi).mpr
    simpa using (mem_finPlacesAbove_iff hp).mp hw
  · intro w hw
    obtain ⟨hP,ho⟩ := (mem_primesOverFinset_iff hb _).mp hw
    refine ⟨⟨w,hP,Ideal.ne_bot_of_liesOver_of_ne_bot hb w⟩, (mem_finPlacesAbove_iff hp).mpr ?_, rfl⟩
    simpa using (Ideal.liesOver_span_iff hP.ne_top hi).mp ho

theorem placeWeight_prime_pow (ψ : Ideal (𝓞 F) → ℂ) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    placeWeight ψ (p ^ n) = lineCoeff ψ p n * Real.log p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [placeWeight, ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.pow_minFac hn,
    lineCoeff, ← sum_finite_places hp (fun w => primeTerm w (ψ w) n), sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have hq := w.q_eq_pow_inertiaDeg ((mem_finPlacesAbove_iff hp).mp hw)
  rw [primeTerm]
  by_cases hd : w.asIdeal.inertiaDeg ℤ ∣ n
  · have he : w.q ^ (n / w.asIdeal.inertiaDeg ℤ) = p ^ n := by
      rw [hq, ← pow_mul, Nat.mul_div_cancel' hd]
    have hj : n / w.asIdeal.inertiaDeg ℤ ≠ 0 := by
      intro hz
      exact hn ((Nat.mul_div_cancel' hd).symm.trans (by rw [hz,mul_zero]))
    have hl : Nat.log w.q (p ^ n) = n / w.asIdeal.inertiaDeg ℤ := by
      rw [← he, Nat.log_pow w.one_lt_q]
    rw [ite_eq_left (show ∃ j : ℕ, j ≠ 0 ∧ w.q ^ j = p ^ n from ⟨_, hj, he⟩),
      ite_eq_left hd, hl, hq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  · have he : ¬∃ j : ℕ, j ≠ 0 ∧ w.q ^ j = p ^ n := by
      rintro ⟨j,_,hj⟩
      rw [hq, ← pow_mul] at hj
      exact hd ⟨j,(Nat.pow_right_injective hp.two_le hj).symm⟩
    rw [ite_eq_right he, ite_eq_right hd, mul_zero, zero_mul]

theorem placeWeight_eq_zero (ψ : Ideal (𝓞 F) → ℂ) {n : ℕ} (hn : ¬ IsPrimePow n) :
    placeWeight ψ n = 0 := by
  unfold placeWeight
  split
  · rfl
  refine sum_eq_zero fun w _ => ite_eq_right ?_
  rintro ⟨j,hj,h⟩
  apply hn
  rw [← h]
  have hp := Nat.absNorm_under_prime w.asIdeal
  have hq : w.q = (w.asIdeal.under ℤ).absNorm ^ w.asIdeal.inertiaDeg ℤ :=
    ((w.asIdeal.under ℤ).absNorm_pow_inertiaDeg w.asIdeal).symm
  rw [hq, ← pow_mul]
  exact hp.isPrimePow.pow (mul_ne_zero (w.asIdeal.inertiaDeg_pos ℤ).ne' hj)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (H : Subgroup (K ≃ₐ[ℚ] K))

theorem induced_eulerCoeff (χ : H →* ℂ) {ψ : Ideal (𝓞 (fixedField H)) → ℂ}
    (hv : HasLocalValues (relativeLine H χ) ψ) :
    eulerCoeff ((arithmeticData K).coeff (H.indClassFun χ)) = placeWeight ψ := by
  funext n
  by_cases hn : IsPrimePow n
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [eulerCoeff_prime_pow _ hp he, induced_line_coeff H χ hv hp he.ne',
      placeWeight_prime_pow _ hp he.ne']
  rw [placeWeight_eq_zero ψ hn, eulerCoeff, vonMangoldt_eq_zero_iff.mpr hn]
  simp

end Colmez
