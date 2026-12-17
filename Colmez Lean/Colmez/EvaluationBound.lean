import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 11.1. The archimedean bound for a mixed determinant

Project the first family onto the span of the second family, preserving all
pairings. Both coordinate determinants can then be bounded by Gram–Schmidt.
This works in arbitrary ambient dimension, with no factorial loss.
-/

noncomputable section

namespace Colmez

open Matrix Module Submodule InnerProductSpace
open scoped Matrix InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {r : ℕ}

/-- Hadamard's inequality for columns in orthonormal coordinates. -/
theorem norm_det_coordinates_le [FiniteDimensional 𝕜 E]
    (b : OrthonormalBasis (Fin r) 𝕜 E) (v : Fin r → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have hdim := finrank_eq_card_basis b.toBasis
  let e := gramSchmidtOrthonormalBasis hdim v
  have hcoord : b.toBasis.det v = b.toBasis.det e * e.toBasis.det v := by
    have h := congrArg (fun f : E [⋀^Fin r]→ₗ[𝕜] 𝕜 => f v)
      (AlternatingMap.eq_smul_basis_det e.toBasis b.toBasis.det)
    simpa [smul_eq_mul] using h
  rw [hcoord, norm_mul, b.det_to_matrix_orthonormalBasis e, one_mul,
    gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
  gcongr with i
  simpa using norm_inner_le_norm (𝕜 := 𝕜) (e i) (v i)

/-- A mixed matrix, with the conjugate-linear variable on the left. -/
def mixedGram (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (u v : Fin r → E) :
    Matrix (Fin r) (Fin r) 𝕜 := Matrix.of fun i j => ⟪u i, v j⟫_𝕜

theorem mixedGram_factor (b : OrthonormalBasis (Fin r) 𝕜 E) (u v : Fin r → E) :
    mixedGram 𝕜 u v = (b.toBasis.toMatrix u)ᴴ * b.toBasis.toMatrix v := by
  ext i j
  simp only [mixedGram, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Module.Basis.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    RCLike.star_def, inner_conj_symm, b.sum_inner_mul_inner]

private theorem norm_det_mixedGram_coordinates_le [FiniteDimensional 𝕜 E]
    (b : OrthonormalBasis (Fin r) 𝕜 E) (z w : Fin r → E) :
    ‖(mixedGram 𝕜 z w).det‖ ≤ (∏ i, ‖z i‖) * ∏ i, ‖w i‖ := by
  rw [mixedGram_factor b z w, Matrix.det_mul, Matrix.det_conjTranspose,
    norm_mul, norm_star, ← Basis.det_apply, ← Basis.det_apply]
  exact mul_le_mul (norm_det_coordinates_le b z) (norm_det_coordinates_le b w)
    (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private theorem mixedGram_independent (u v : Fin r → E)
    (h : (mixedGram 𝕜 u v).det ≠ 0) : LinearIndependent 𝕜 v := by
  let A : E →ₗ[𝕜] Fin r → 𝕜 := LinearMap.pi fun i => innerₛₗ 𝕜 (u i)
  have he : A ∘ v = (mixedGram 𝕜 u v).col := by
    funext i j
    exact innerₛₗ_apply_apply 𝕜 (u j) (v i)
  apply LinearIndependent.of_comp A
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero h

private theorem norm_det_mixedGram_on_subspace (P : Submodule 𝕜 E) [FiniteDimensional 𝕜 P]
    (hd : finrank 𝕜 P = Fintype.card (Fin r)) (u : Fin r → E) (w : Fin r → P) :
    ‖(mixedGram 𝕜 u (fun i => (w i : E))).det‖ ≤
      (∏ i, ‖u i‖) * ∏ i, ‖(w i : E)‖ := by
  let z : Fin r → P := fun i => P.orthogonalProjectionOnto (u i)
  let b := gramSchmidtOrthonormalBasis hd w
  have heq : mixedGram 𝕜 u (fun i => (w i : E)) = mixedGram 𝕜 z w := by
    ext i j
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (w j) (u i)).symm
  have hz : (∏ i, ‖z i‖) ≤ ∏ i, ‖u i‖ := by
    gcongr with i
    exact P.norm_orthogonalProjectionOnto_apply_le (u i)
  rw [heq]
  change ‖(mixedGram 𝕜 z w).det‖ ≤ (∏ i, ‖u i‖) * ∏ i, ‖w i‖
  apply (norm_det_mixedGram_coordinates_le b z w).trans
  exact mul_le_mul_of_nonneg_right hz (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- Exterior Cauchy–Schwarz followed by Hadamard, in one estimate.
In particular the two lists of vectors may come from different embeddings. -/
theorem norm_det_mixedGram_le (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    (u v : Fin r → E) :
    ‖(mixedGram 𝕜 u v).det‖ ≤ (∏ i, ‖u i‖) * ∏ i, ‖v i‖ := by
  by_cases h : (mixedGram 𝕜 u v).det = 0
  · rw [h, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hv := mixedGram_independent u v h
  let P := span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 P := Module.Finite.span_of_finite 𝕜 (Set.finite_range v)
  let w : Fin r → P := fun i => ⟨v i, subset_span (Set.mem_range_self i)⟩
  exact norm_det_mixedGram_on_subspace P (finrank_span_eq_card hv) u w

end Colmez
