import ColmezArithmetic.LineResidue
import SharedLean.Artin.PowerSum

/-!
# Which residue powers occur in a relative Galois group?

A lift acting trivially on the base forces the exponent of absolute
Frobenius to be divisible by the degree of the base prime. In the
opposite direction take a power of the relative Frobenius.
-/
noncomputable section
open Finset NumberField SharedLean.Artin
open scoped Classical Pointwise
namespace Colmez
variable {F K : Type*} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] {p n : ℕ}
  {w : Ideal (𝓞 F)} {W : Ideal (𝓞 K)}

theorem degree_dvd_of_power (hp : p.Prime) [w.IsPrime] [w.LiesOver (Ideal.span {(p : ℤ)})]
    (h : ∀ x : 𝓞 F, x - x ^ (p ^ n) ∈ w) : w.inertiaDeg ℤ ∣ n := by
  have hi := Nat.prime_iff_prime_int.mp hp
  have hb : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hb
  have hw := Ideal.ne_bot_of_liesOver_of_ne_bot hb w
  have := (inferInstance : w.IsPrime).isMaximal hw
  let := Ideal.Quotient.field (Ideal.span {(p : ℤ)})
  let := Ideal.Quotient.field w
  have := Ring.HasFiniteQuotients.finiteQuotient hb
  have := Ring.HasFiniteQuotients.finiteQuotient hw
  let := Fintype.ofFinite (ℤ ⧸ Ideal.span {(p : ℤ)})
  have hcard : Fintype.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_natCast]
    simp
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}), ← FiniteField.orderOf_frobeniusAlgHom]
  apply orderOf_dvd_of_pow_eq_one
  ext x
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, hcard, AlgHom.one_apply]
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  change (Ideal.Quotient.mk w x) ^ (p ^ n) = _
  rw [← map_pow]
  exact (Ideal.Quotient.eq.mpr (h x)).symm

omit [NumberField K] in
theorem lift_degree_dvd (hp : p.Prime) [w.IsPrime] [w.LiesOver (Ideal.span {(p : ℤ)})]
    [W.LiesOver w] {g : K ≃ₐ[F] K} (h : LiftsPower W (p ^ n) g) :
    w.inertiaDeg ℤ ∣ n := by
  apply degree_dvd_of_power hp
  intro x
  have he : g • (algebraMap (𝓞 F) (𝓞 K) x) = algebraMap (𝓞 F) (𝓞 K) x := by
    apply Subtype.ext
    exact g.commutes (x : F)
  rw [Ideal.mem_of_liesOver W, map_sub, map_pow]
  simpa only [he] using h (algebraMap (𝓞 F) (𝓞 K) x)

omit [NumberField K] in
theorem relative_power [w.IsPrime] [w.LiesOver (Ideal.span {(p : ℤ)})]
    [W.LiesOver w] {g : K ≃ₐ[F] K} (hg : IsArithFrobAt (𝓞 F) g W) :
    LiftsPower W (p ^ w.inertiaDeg ℤ) g := by
  have hd : Nat.card (𝓞 F ⧸ W.under (𝓞 F)) = p ^ w.inertiaDeg ℤ := by
    rw [← Ideal.over_def W w, ← Ideal.absNorm_eq_natCard]
    simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) w).symm
  intro x
  have ht := hg x
  rw [hd] at ht
  exact ht

/-- This includes ramification in K/F. The local value already vanishes
when the character is nontrivial on inertia. -/
theorem relative_trace (hp : p.Prime) (hn : n ≠ 0) [w.IsPrime]
    [w.LiesOver (Ideal.span {(p : ℤ)})] [W.LiesOver w]
    {g : K ≃ₐ[F] K} (hg : IsArithFrobAt (𝓞 F) g W) (χ : (K ≃ₐ[F] K) →* ℂ) :
    powerSum W (p ^ n) χ =
      (Fintype.card (W.inertia (K ≃ₐ[F] K)) : ℂ) *
        if w.inertiaDeg ℤ ∣ n then localValue W χ g ^ (n / w.inertiaDeg ℤ) else 0 := by
  by_cases hd : w.inertiaDeg ℤ ∣ n
  · have he := Nat.mul_div_cancel' hd
    have hv : n / w.inertiaDeg ℤ ≠ 0 := fun h => hn (he.symm.trans (by rw [h, mul_zero]))
    have hz := (relative_power (w := w) (p := p) hg).sum_character_pow χ hv
    rw [← pow_mul, he] at hz
    simpa only [hd, ↓reduceIte] using hz
  · rw [powerSum_zero χ (fun _ h => hd (lift_degree_dvd (w := w) hp h))]
    simp only [hd, ↓reduceIte, mul_zero]

end Colmez
