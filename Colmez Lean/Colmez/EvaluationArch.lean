import Colmez.Evaluation
import Colmez.EvaluationBound

/-!
# Section 11.1. Sum over complex embeddings

Here `T` is the coordinate matrix of the Weyl embedding into the ambient
orthonormal tensor basis. The same matrix of the form occurs at all complex
embeddings. A permutation identifies the embeddings on the left and right.
-/

noncomputable section

namespace Colmez

open Matrix
open scoped Matrix InnerProductSpace

variable {r : ℕ} {K J L S : Type*} [Field K] [Fintype J] [Fintype L]

/-- The columns, with the Hilbert norm rather than the supremum norm. -/
def hilbertColumns (V : Matrix L (Fin r) ℂ) (i : Fin r) : EuclideanSpace ℂ L :=
  WithLp.toLp 2 (V.col i)

theorem mixedGram_hilbertColumns (U V : Matrix L (Fin r) ℂ) :
    mixedGram ℂ (hilbertColumns U) (hilbertColumns V) = Uᴴ * V := by
  ext i j
  rw [mixedGram, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

/-- After applying an embedding, the two lists in the mixed Gram determinant
are obtained from distinct embeddings related by conjugation. -/
theorem evaluationDet_at_infinity (c : K →+* K) (G : Matrix J J K)
    (V : Matrix J (Fin r) K) (σ τ : K →+* ℂ) (hστ : ∀ a, σ (c a) = star (τ a))
    (T : Matrix L J ℂ) (hG : G.map σ = Tᴴ * T) :
    σ (evaluationDet c G V) =
      (mixedGram ℂ (hilbertColumns (T * V.map τ)) (hilbertColumns (T * V.map σ))).det := by
  rw [map_evaluationDet c G V σ τ hστ, mixedGram_hilbertColumns,
    hG, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem prod_norm_le_exp {E : Type*} [NormedAddCommGroup E] (v : Fin r → E)
    {B : ℝ} (hv : ∀ i, ‖v i‖ ^ 2 ≤ Real.exp B) :
    ∏ i, ‖v i‖ ≤ Real.exp (r * (B / 2)) := by
  apply le_trans (b := ∏ _ : Fin r, Real.exp (B / 2)) _ (by simp [Real.exp_nat_mul])
  gcongr with i
  rw [Real.exp_half]
  exact Real.le_sqrt_of_sq_le (hv i)

/-- The archimedean inequality before dividing by the number of embeddings.
The input `B` bounds logarithms of *squared* column norms. -/
theorem archimedean_sum_le [Fintype S] (c : K →+* K) (G : Matrix J J K)
    (V : Matrix J (Fin r) K) (hD : evaluationDet c G V ≠ 0)
    (σ : S → K →+* ℂ) (ρ : Equiv.Perm S) (hρ : ∀ s a, σ s (c a) = star (σ (ρ s) a))
    (T : Matrix L J ℂ) (hG : ∀ s, G.map (σ s) = Tᴴ * T)
    (B : S → ℝ) (hB : ∀ s i, ‖hilbertColumns (T * V.map (σ s)) i‖ ^ 2 ≤ Real.exp (B s)) :
    (∑ s, Real.log ‖σ s (evaluationDet c G V)‖) ≤ r * ∑ s, B s := by
  let v (s : S) := hilbertColumns (T * V.map (σ s))
  have hp (s : S) : (∏ i, ‖v s i‖) ≤ Real.exp (r * (B s / 2)) :=
    prod_norm_le_exp (v s) (hB s)
  calc
    _ ≤ ∑ s, (r * (B (ρ s) / 2) + r * (B s / 2)) := by
      apply Finset.sum_le_sum
      intro s _
      have hn : 0 < ‖σ s (evaluationDet c G V)‖ :=
        norm_pos_iff.mpr ((map_ne_zero_iff (σ s) (σ s).injective).mpr hD)
      rw [Real.log_le_iff_le_exp hn, evaluationDet_at_infinity c G V _ _ (hρ s) T (hG s),
        Real.exp_add]
      exact (norm_det_mixedGram_le ℂ (v (ρ s)) (v s)).trans
        (mul_le_mul (hp (ρ s)) (hp s) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (Real.exp_nonneg _))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.sum_div, Equiv.sum_comp ρ B]
      ring

end Colmez
