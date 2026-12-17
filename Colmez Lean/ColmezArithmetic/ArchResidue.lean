import Lib.Adelic.Adeles.SemilocalProducts

/-!
# Reduction of bounded algebraic integers

For every CM field, a tuple of integral entries whose conjugates have
modulus at most B is determined by its reduction modulo 1 + 2 B.
The modulus and the resulting box count are uniform in the field.
-/

noncomputable section

namespace Colmez.Arch

open NumberField New

variable {E : Type} [Field E] [CMType E]

/-- A collision in the residue ring forces every conjugate of the
integral quotient to have modulus strictly below one. -/
theorem eq_of_small_congruent {B : ℕ} {a b : 𝓞 E}
    (ha : ∀ w : InfinitePlace E, ‖Φ w a‖ ≤ B)
    (hb : ∀ w : InfinitePlace E, ‖Φ w b‖ ≤ B)
    (h : (↑(1 + 2 * B : ℕ) : 𝓞 E) ∣ a - b) : a = b := by
  obtain ⟨z, hz⟩ := h
  have hsmall (w : InfinitePlace E) : w z < 1 := by
    have he : (a : E) - b = (↑(1 + 2 * B : ℕ) : E) * z := by
      have h := congrArg (algebraMap (𝓞 E) E) hz
      rw [map_sub, map_mul, map_natCast] at h
      exact h
    have hbound : ‖Φ w ((a : E) - b)‖ ≤ (B : ℝ) + B := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add (ha w) (hb w))
    rw [he, map_mul, norm_mul, map_natCast, Complex.norm_natCast] at hbound
    have h' : ‖Φ w z‖ < 1 := by
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (1 + 2 * B))
      rw [mul_one]
      refine hbound.trans_lt ?_
      push_cast
      linarith
    simpa only [← InfinitePlace.apply, mk_Φ] using h'
  have hz0 : z = 0 := by
    by_contra hn
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact (hsmall w).not_ge (InfinitePlace.one_le_of_lt_one hn fun {v} _ => hsmall v)
  exact sub_eq_zero.mp (by rw [hz, hz0, mul_zero])

/-- Counting codes by reducing each coordinate in the full ring of
integers. The index is the exact norm of the principal ideal. -/
theorem card_small_integral_tuples {X I : Type*} [Fintype I] {B : ℕ}
    (t : X → I → E) (hinj : Function.Injective t)
    (hint : ∀ x i, IsIntegral ℤ (t x i))
    (hsize : ∀ x i (w : InfinitePlace E), ‖Φ w (t x i)‖ ≤ B) :
    Nat.card X ≤ (1 + 2 * B) ^ (2 * Core.numInfPlaces E * Fintype.card I) := by
  let J := Ideal.span {(↑(1 + 2 * B : ℕ) : 𝓞 E)}
  have hJ : J ≠ ⊥ := by
    unfold J
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (by omega)
  let := Ring.HasFiniteQuotients.finiteQuotient hJ
  let v : X → I → 𝓞 E := fun x i => ⟨t x i, hint x i⟩
  let f : X → I → 𝓞 E ⧸ J := fun x i => Ideal.Quotient.mk J (v x i)
  have hf : Function.Injective f := by
    intro x y h
    apply hinj
    funext i
    have hd : (↑(1 + 2 * B : ℕ) : 𝓞 E) ∣
        v x i - v y i :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun h i))
    exact congrArg (fun a : 𝓞 E => (a : E))
      (eq_of_small_congruent (a := v x i) (b := v y i) (hsize x i) (hsize y i) hd)
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  rw [Nat.card_fun, ← Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  unfold J
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
    ← pow_mul]

end Colmez.Arch
