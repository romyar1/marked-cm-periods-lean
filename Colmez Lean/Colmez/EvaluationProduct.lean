import Colmez.EvaluationArch
import Colmez.EvaluationFinite
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
# Section 11.1. Product formula on the image

We use the normalized absolute values of Mathlib's number-field product
formula. Every complex embedding occurs once. At finite places the local
degree is already incorporated in the absolute value.
-/

noncomputable section

namespace Colmez

open NumberField Matrix
open scoped Matrix ComplexOrder

variable {K : Type*} [Field K]

/-- Conjugate the embedding on both sides. The conjugation on the field of
definition need not be central. -/
def conjugateEmbeddings (c : K →+* K) (hc : Function.Involutive c) :
    Equiv.Perm (K →+* ℂ) :=
  Function.Involutive.toPerm (fun σ => ComplexEmbedding.conjugate (σ.comp c)) (by
    intro σ
    ext x
    change star (star (σ (c (c x)))) = σ x
    rw [star_star, hc])

theorem conjugateEmbeddings_apply (c : K →+* K) (hc : Function.Involutive c)
    (σ : K →+* ℂ) (x : K) :
    σ (c x) = star (conjugateEmbeddings c hc σ x) :=
  (star_star (σ (c x))).symm

variable [NumberField K]

/-- The product formula with the infinite places expanded to embeddings. -/
theorem sum_log_embeddings_eq_finite {x : K} (hx : x ≠ 0) :
    (∑ σ : K →+* ℂ, Real.log ‖σ x‖) = ∑ᶠ w : FinitePlace K, -Real.log (w x) := by
  classical
  have hi : (∏ σ : K →+* ℂ, ‖σ x‖) = ∏ w : InfinitePlace K, w x ^ w.mult := by
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ‖φ x‖)]
    apply Finset.prod_congr rfl
    intro w _
    have he (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
        ‖φ x‖ = w x := by rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
    rw [Finset.prod_congr rfl he, Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  have h := NumberField.prod_abs_eq_one hx
  rw [← hi] at h
  have hn (σ : K →+* ℂ) : ‖σ x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hx)
  have hh := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_prod (fun σ _ => hn σ), Real.log_finprod (fun _ => FinitePlace.pos_iff.mpr hx),
    Real.log_one] at hh
  rw [finsum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left hh

variable {r : ℕ} {J L : Type*} [Fintype J] [Fintype L]

/-- The finite logarithmic sum is bounded by the archimedean column sum,
with positivity used only at one embedding and no rank hypothesis at other
embeddings. -/
theorem evaluation_product_formula_le (c : K →+* K) (hc : Function.Involutive c)
    (G : Matrix J J K) (V : Matrix J (Fin r) K)
    (σ₀ : K →+* ℂ) (hσ₀ : ∀ x, σ₀ (c x) = star (σ₀ x))
    (hpos : (G.map σ₀).PosDef) (hinj : Function.Injective (V.map σ₀).mulVec)
    (T : Matrix L J ℂ) (hG : ∀ σ : K →+* ℂ, G.map σ = Tᴴ * T)
    (B : (K →+* ℂ) → ℝ)
    (hB : ∀ (σ : K →+* ℂ) i, ‖hilbertColumns (T * V.map σ) i‖ ^ 2 ≤ Real.exp (B σ)) :
    (∑ᶠ w : FinitePlace K, -Real.log (w (evaluationDet c G V))) ≤ r * ∑ σ, B σ := by
  have hD := evaluationDet_ne_zero c G V σ₀ hσ₀ hpos hinj
  rw [← sum_log_embeddings_eq_finite hD]
  exact archimedean_sum_le c G V hD id (conjugateEmbeddings c hc)
    (conjugateEmbeddings_apply c hc) T hG B hB

end Colmez
