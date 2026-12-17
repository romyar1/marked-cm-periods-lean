import ColmezArithmetic.FixedPrincipal
import ColmezArithmetic.FixedReal

/-!
# A unit similitude for each bottom block at every fixed prime

Write p^h = zy where z generates a power of the selected prime P
and y is prime to P. As P and its conjugate are distinct, v = z̄ y
is a unit at P. Its multiplier is p^(2h), with h the class number.
-/

noncomputable section
namespace Colmez.Local.Fixed

open New NumberField SharedLean.CM
open scoped Classical Pointwise

variable {F : Type} [Field F] [CMType F]

theorem conjugate_avoids {P : Ideal (𝓞 F)} (hP : P.IsPrime)
    (hsep : (conjugation F).val • P ≠ P) {z : 𝓞 F}
    {e : ℕ} (hz : P ^ e = Ideal.span {z}) : star z ∉ P := by
  intro h
  have hmem {x : 𝓞 F} (hx : x ∈ P) : star x ∈ P := by
    have hh := Ideal.pow_mem_pow hx e
    rw [hz, Ideal.mem_span_singleton] at hh
    obtain ⟨y,hy⟩ := hh
    apply hP.mem_of_pow_mem e
    rw [← star_pow, hy, star_mul]
    exact P.mul_mem_left _ h
  apply hsep
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_eq_of_mul_eq_one_left (conjugation F).sq]
  change star x ∈ P ↔ x ∈ P
  exact ⟨fun hx => by simpa only [star_star] using hmem hx, hmem⟩

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem unit_multiplier (p : Nat.Primes) (ψ : F →+* PadicAlgCl p.val)
    (hs : Colmez.Separated F p.val) :
    ∃ (v : 𝓞 F) (n : ℕ), v * star v = (n : 𝓞 F) ∧
      ‖ψ v‖ = 1 ∧ ‖(n : ℂ_[p.val])‖ < 1 := by
  let w := placeOfEmb ψ
  obtain ⟨e,z,y,hz,hy,hy'⟩ :=
    prime_part w.isPrime w.ne_bot (show (p.val : 𝓞 F) ≠ 0 by exact_mod_cast p.property.ne_zero)
  have hu := conjugate_avoids w.isPrime (hs _ w.isPrime (padic_place_liesOver ψ)) hz
  let v := star z * y
  have hv : v ∉ w.asIdeal := fun h => (w.isPrime.mem_or_mem h).elim hu hy'
  refine ⟨v, (p.val ^ classNumber F) ^ 2, ?_, ?_, ?_⟩
  · dsimp [v]
    rw [star_mul, star_star, Nat.cast_pow, Nat.cast_pow]
    have he := congrArg star hy
    rw [star_mul, star_pow, star_natCast] at he
    calc
      _ = (z * y) * (star y * star z) := by ring
      _ = _ := by rw [hy, he, sq]
  · exact le_antisymm (norm_le_one_of_isIntegral ψ v.property)
      (le_of_not_gt fun h => hv ((mem_placeOfEmb ψ _).mpr h))
  · rw [Nat.cast_pow,Nat.cast_pow,norm_pow,norm_pow]
    exact pow_lt_one₀ (by positivity)
      (pow_lt_one₀ (norm_nonneg _) norm_p_lt_one (classNumber_pos F).ne') (by decide)

end Colmez.Local.Fixed
