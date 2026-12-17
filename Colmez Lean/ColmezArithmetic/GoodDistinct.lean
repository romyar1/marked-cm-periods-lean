import ColmezArithmetic.GoodResiduePeriod

/-!
# Separation of the residue embeddings in one Frobenius orbit
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField Polynomial New.Colmez
open scoped Classical

/-- Two powers below the field cardinality that agree everywhere
on the residue field have equal exponents. -/
theorem distinct_powers {k : Type} [Field k] [Fintype k] {a b : ℕ}
    (ha : a < Fintype.card k) (hb : b < Fintype.card k) (he : ∀ x : k, x ^ a = x ^ b) :
    a = b := by
  have hh : (X : k[X]) ^ a = X ^ b := by
    by_contra hn
    let P := (X : k[X]) ^ a - X ^ b
    have hp : P ≠ 0 := sub_ne_zero.mpr hn
    have hl : (Finset.univ : Finset k).val ⊆ P.roots := by
      intro x _
      apply (Polynomial.mem_roots hp).mpr
      simp [Polynomial.IsRoot,P,he]
    have hd := Polynomial.card_le_degree_of_subset_roots hl
    rw [Finset.card_univ] at hd
    have hu : P.natDegree ≤ max a b := by
      simpa using natDegree_sub_le ((X : k[X]) ^ a) (X ^ b)
    exact (max_lt ha hb).not_ge (hd.trans hu)
  simpa using congrArg Polynomial.natDegree hh

attribute [local instance] periodPrime

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

theorem residue_frobenius_injective (p : Nat.Primes) (φ : E →+* PadicAlgCl p.val) {n m : ℕ}
    (hn : n < (placeOfEmb φ).asIdeal.inertiaDeg ℤ)
    (hm : m < (placeOfEmb φ).asIdeal.inertiaDeg ℤ)
    (h : ∀ z : 𝓞 E, z ^ (p.val ^ n) - z ^ (p.val ^ m) ∈ (placeOfEmb φ).asIdeal) :
    n = m := by
  let w := placeOfEmb φ
  have := padic_place_liesOver φ
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 E ⧸ w.asIdeal)
  have hc : p.val ^ w.asIdeal.inertiaDeg ℤ = Fintype.card (𝓞 E ⧸ w.asIdeal) := by
    rw [Ideal.pow_inertiaDeg,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  apply (pow_right_strictMono₀ p.property.one_lt).injective
  refine distinct_powers (k := 𝓞 E ⧸ w.asIdeal)
    ((Nat.pow_lt_pow_right p.property.one_lt hn).trans_eq hc)
    ((Nat.pow_lt_pow_right p.property.one_lt hm).trans_eq hc) ?_
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow,← map_pow]
  exact Ideal.Quotient.eq.mpr (h z)

theorem residueFiber_injective (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val)
    (τ ρ : E →ₐ[ℚ] K) {n m : ℕ}
    (hn : n < (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.inertiaDeg ℤ)
    (hm : m < (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.inertiaDeg ℤ)
    (h₁ : ρ ∈ residueFiber τ p ι n) (h₂ : ρ ∈ residueFiber τ p ι m) : n = m := by
  refine residue_frobenius_injective p (ι.comp τ.toRingHom) hn hm ?_
  intro z
  let q := (placeOfEmb ι).asIdeal
  have he₁ : integralLabel ρ z - integralLabel τ z ^ (p.val ^ n) ∈ q :=
    (mem_placeOfEmb ι _).mpr ((Finset.mem_filter.mp h₁).2 z)
  have he₂ : integralLabel ρ z - integralLabel τ z ^ (p.val ^ m) ∈ q :=
    (mem_placeOfEmb ι _).mpr ((Finset.mem_filter.mp h₂).2 z)
  have hq := q.sub_mem he₂ he₁
  rw [sub_sub_sub_cancel_left] at hq
  rw [mem_placeOfEmb]
  change ‖ι (τ ((z : E) ^ (p.val ^ n) - (z : E) ^ (p.val ^ m)))‖ < 1
  rw [map_sub τ,map_pow τ,map_pow τ]
  have hz := (mem_placeOfEmb ι _).mp hq
  change ‖ι ((τ (z : E)) ^ (p.val ^ n) - (τ (z : E)) ^ (p.val ^ m))‖ < 1 at hz
  exact hz

end Colmez.Local.Good
