import SharedLean.CM.Galois
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Recovering the individual complex periods from the trace pairing

The alternating form is evaluated on a rational generator on one
side and its translates by the CM field on the other. Independence
of embeddings determines each coefficient, including its phase.
-/
noncomputable section
open NumberField Finset Module Complex
open scoped ComplexConjugate Classical Real
namespace SharedLean.CM
variable {E ι : Type*} [Field E] [NumberField E] [Fintype ι]

def pairedEmbeddings (τ : ι → E →ₐ[ℚ] ℂ) : ι ⊕ ι → E →ₐ[ℚ] ℂ :=
  Sum.elim τ (fun i => bar E (τ i))

theorem paired_bijective {τ : ι → E →ₐ[ℚ] ℂ} (hi : Function.Injective τ)
    (hd : ∀ i j, τ i ≠ bar E (τ j)) (hc : 2 * Fintype.card ι = finrank ℚ E) :
    Function.Bijective (pairedEmbeddings τ) := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_sum, AlgHom.card, ← two_mul]
  refine ⟨?_, hc⟩
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hi h)
  · exact False.elim (hd i j h)
  · exact False.elim (hd j i h.symm)
  · change bar E (τ i) = bar E (τ j) at h
    exact congrArg Sum.inr (hi (AlgHom.ext fun x =>
      (starRingEnd ℂ).injective (AlgHom.congr_fun h x)))

theorem trace_coordinates {τ : ι → E →ₐ[ℚ] ℂ} (he : Function.Bijective (pairedEmbeddings τ))
    (u : ι → ℂ) (h : ∀ x : E, (∑ i, (u i * conj (τ i x)).im) / π = (Algebra.trace ℚ E x : ℝ))
    (i : ι) : u i = 2 * (π : ℂ) * I := by
  let a : ℂ := 2 * (π : ℂ) * I
  let f : ι ⊕ ι → ℂ := Sum.elim (fun j => -conj (u j) - a) (fun j => u j - a)
  have hi := (linearIndependent_algHom_toLinearMap ℚ E ℂ).comp _ he.injective
  have hf : ∑ j, f j • (pairedEmbeddings τ j).toLinearMap = 0 := by
    apply LinearMap.ext
    intro x
    have ht : (Algebra.trace ℚ E x : ℂ) = (∑ j, τ j x) + ∑ j, conj (τ j x) := by
      change algebraMap ℚ ℂ (Algebra.trace ℚ E x) = _
      rw [trace_eq_sum_embeddings ℂ,
        ← Equiv.sum_comp (Equiv.ofBijective _ he) (fun ρ : E →ₐ[ℚ] ℂ => ρ x), Fintype.sum_sum_type]
      rfl
    have hx := congrArg (fun y : ℝ => (y : ℂ)) ((div_eq_iff Real.pi_ne_zero).mp (h x))
    simp only [ofReal_sum, ofReal_mul, ofReal_ratCast, ht] at hx
    have hz : (∑ j, (u j * conj (τ j x) - conj (u j) * τ j x)) =
        a * ((∑ j, τ j x) + ∑ j, conj (τ j x)) := by
      calc
        _ = ∑ j, (2 : ℂ) * ((u j * conj (τ j x)).im : ℂ) * I := by
          refine sum_congr rfl fun j _ => ?_
          simpa only [map_mul, starRingEnd_apply, star_star, ofReal_mul, ofReal_ofNat] using
            sub_conj (u j * conj (τ j x))
        _ = _ := by rw [← sum_mul, ← mul_sum, hx]; unfold a; ring
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply,
      Fintype.sum_sum_type, pairedEmbeddings, f, Sum.elim_inl, Sum.elim_inr, bar_apply,
      sub_mul, sum_sub_distrib, neg_mul, sum_neg_distrib, ← mul_sum, LinearMap.zero_apply]
    rw [sum_sub_distrib] at hz
    linear_combination hz
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hi f hf) (.inr i))

end SharedLean.CM
