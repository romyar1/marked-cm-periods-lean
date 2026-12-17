import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite sums in the integral gauge

Sections 8 and 11. Neither the number of intermediate coordinates nor
the number of summands in a class sum enlarges an ultrametric bound.
-/

namespace Colmez

open Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The ultrametric determinant inequality with separate column bounds. -/
theorem ultra_norm_det_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (B : I → ℝ) (hB : ∀ i, 0 ≤ B i) (hA : ∀ i j, ‖A i j‖ ≤ B j) :
    ‖A.det‖ ≤ ∏ j, B j := by
  rw [Matrix.det_apply']
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (prod_nonneg fun i _ => hB i)
  intro σ _
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one K _)).trans ?_
  gcongr with j
  exact hA (σ j) j

/-- A single rectangular matrix in integral coordinates. The bound has
no factor depending on either matrix dimension. -/
theorem ultra_mulVec_le {I J : Type*} [Fintype J] (A : Matrix I J K) (x : J → K)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ B)
    (hx : ∀ j, ‖x j‖ ≤ C) (i : I) : ‖A.mulVec x i‖ ≤ B * C := by
  rw [Matrix.mulVec_apply, dotProduct]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB hC)
  intro j _
  rw [norm_mul]
  exact mul_le_mul (hA i j) (hx j) (norm_nonneg _) hB

/-- The entries in a fully expanded finite chain may depend jointly
on the summation index. In particular, the coefficient need not
factor over the edges. -/
theorem ultra_chain_le {T : Type*} {m : ℕ} (terms : Finset T) (c : T → K)
    (entry : T → Fin m → K) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ t ∈ terms, ‖c t‖ ≤ 1)
    (he : ∀ t ∈ terms, ∀ i, ‖entry t i‖ ≤ B) :
    ‖∑ t ∈ terms, c t * ∏ i, entry t i‖ ≤ B ^ m := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hB m)
  intro t ht
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (hc t ht)).trans ?_
  calc
    _ ≤ ∏ _i : Fin m, B := by
      gcongr with i
      exact he t ht i
    _ = _ := by simp

/-- Conversion to the normalization `v_p(p) = 1`, without taking the
logarithm of a possibly zero output. -/
theorem ultra_chain_rpow_le {T : Type*} {m : ℕ} (terms : Finset T) (c : T → K)
    (entry : T → Fin m → K) {p g : ℝ} (hp : 0 < p) (hc : ∀ t ∈ terms, ‖c t‖ ≤ 1)
    (he : ∀ t ∈ terms, ∀ i, ‖entry t i‖ ≤ p ^ (-g)) :
    ‖∑ t ∈ terms, c t * ∏ i, entry t i‖ ≤ p ^ (-(m * g)) := by
  rw [mul_comm (m : ℝ), ← neg_mul, Real.rpow_mul_natCast hp.le]
  exact ultra_chain_le terms c entry (Real.rpow_nonneg hp.le _) hc he

end Colmez
