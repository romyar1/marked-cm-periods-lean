import ColmezArithmetic.FixedRadii

/-!
# Periodicity at the local residue degree
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField
open scoped Classical

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
local instance periodPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem residue_power (p : Nat.Primes) (φ : E →+* PadicAlgCl p.val) (x : 𝓞 E) :
    x ^ (p.val ^ (placeOfEmb φ).asIdeal.inertiaDeg ℤ) - x ∈ (placeOfEmb φ).asIdeal := by
  let w := placeOfEmb φ
  have := padic_place_liesOver φ
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 E ⧸ w.asIdeal)
  rw [Ideal.pow_inertiaDeg,Ideal.absNorm_eq_natCard,← Ideal.Quotient.eq,map_pow,
    Nat.card_eq_fintype_card]
  exact FiniteField.pow_card _

/-- The true residue degree, with no enlargement to the degree of a
normal closure, is a period for the sets of lifted embeddings. -/
theorem residueFiber_period (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val)
    (τ : E →ₐ[ℚ] K) (n : ℕ) :
    residueFiber τ p ι (n + (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.inertiaDeg ℤ) =
      residueFiber τ p ι n := by
  let h := (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.inertiaDeg ℤ
  let q := Ideal.Quotient.mk (placeOfEmb ι).asIdeal
  have hk (x : 𝓞 E) : q (integralLabel τ x ^ (p.val ^ h)) = q (integralLabel τ x) := by
    apply Ideal.Quotient.eq.mpr
    rw [mem_placeOfEmb]
    have hh := (mem_placeOfEmb (ι.comp τ.toRingHom) _).mp
      (residue_power p (ι.comp τ.toRingHom) x)
    change ‖ι (τ ((x : E) ^ (p.val ^ h) - (x : E)))‖ < 1 at hh
    rw [map_sub,map_pow] at hh
    exact hh
  ext ρ
  simp only [residueFiber,Finset.mem_filter,Finset.mem_univ,true_and]
  apply forall_congr'
  intro x
  change ‖ι ((integralLabel ρ x - integralLabel τ x ^ (p.val ^ (n+h)) : 𝓞 K) : K)‖ < 1 ↔
    ‖ι ((integralLabel ρ x - integralLabel τ x ^ (p.val ^ n) : 𝓞 K) : K)‖ < 1
  rw [← mem_placeOfEmb,← mem_placeOfEmb,← Ideal.Quotient.eq,← Ideal.Quotient.eq,
    Nat.add_comm n h,pow_add,pow_mul]
  change q _ = q ((integralLabel τ x ^ (p.val ^ h)) ^ (p.val ^ n)) ↔ q _ = q _
  rw [map_pow,hk,map_pow]

end Colmez.Local.Good
