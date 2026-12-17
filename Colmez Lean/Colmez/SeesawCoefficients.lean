import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Clearing the translation coefficients in §6

The individual pair expansions are indexed by finite families, so repeated
translations are allowed. `Z = M^(f n_m^2)`. The bound is uniform under
arbitrary field embeddings and is imposed on the pre-gluing coefficients.
-/

noncomputable section

open Finset

namespace Colmez.Seesaw

variable {J U : Type*} [Fintype J] [Fintype U] [DecidableEq J]
    {T : J → Type*} [∀ j, Fintype (T j)]

/-- Clear the single denominator for the product of all pair expansions
and add over the cut. Here `U` indexes the coset tuples and `J` the pairs. -/
def cleared (Z m : ℕ) (a : U → ∀ j, T j → ℂ) (t : ∀ j, T j) : ℂ :=
  (Z : ℂ) ^ (2 * m) * ∑ u, ∏ j, a u j (t j)

omit [DecidableEq J] [∀ j, Fintype (T j)] in
/-- Each pair has denominator dividing `Z^4` and there are `m/2` pairs. -/
theorem cleared_integral {Z m : ℕ} (hm : 2 * Fintype.card J = m)
    (a : U → ∀ j, T j → ℂ)
    (ha : ∀ u j t, IsIntegral ℤ ((Z : ℂ) ^ 4 * a u j t)) (t : ∀ j, T j) :
    IsIntegral ℤ (cleared Z m a t) := by
  unfold cleared
  rw [mul_sum, ← mem_integralClosure_iff]
  apply (integralClosure ℤ ℂ).sum_mem
  intro u _
  have h := (integralClosure ℤ ℂ).prod_mem (t := univ)
    (f := fun j ↦ (Z : ℂ) ^ 4 * a u j (t j)) (fun j _ ↦ ha u j (t j))
  rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul,
    show 4 * Fintype.card J = 2 * m by omega] at h
  exact h

/-- Products of pair expansions of mass at most one still have mass at
most one, including when one of the index sets is empty. -/
theorem tuple_mass (a : ∀ j, T j → ℂ) (σ : ℂ →+* ℂ)
    (ha : ∀ j, ∑ t, ‖σ (a j t)‖ ≤ 1) :
    ∑ t : ∀ j, T j, ‖σ (∏ j, a j (t j))‖ ≤ 1 := by
  simp_rw [map_prod, norm_prod]
  rw [← Fintype.prod_sum (f := fun j t ↦ ‖σ (a j t)‖)]
  suffices ∀ s : Finset J, (∏ j ∈ s, ∑ t, ‖σ (a j t)‖) ≤ 1 from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj]
    exact (mul_le_of_le_one_right (sum_nonneg (fun _ _ ↦ norm_nonneg _)) ih).trans (ha j)

/-- The whole coefficient cost is bounded by `Z^(3m)`. The sum over the
cut is taken before applying the triangle inequality. -/
theorem cleared_mass {Z m : ℕ} (hu : Fintype.card U ≤ Z ^ m)
    (a : U → ∀ j, T j → ℂ) (σ : ℂ →+* ℂ)
    (ha : ∀ u j, ∑ t, ‖σ (a u j t)‖ ≤ 1) :
    ∑ t, ‖σ (cleared Z m a t)‖ ≤ (Z : ℝ) ^ (3 * m) := by
  simp only [cleared, map_mul, map_pow, map_natCast, norm_mul, norm_pow,
    Complex.norm_natCast, map_sum]
  rw [← mul_sum, show 3 * m = 2 * m + m by omega, pow_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  calc
    _ ≤ ∑ t : ∀ j, T j, ∑ u, ‖σ (∏ j, a u j (t j))‖ := by
      exact sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ = ∑ u, ∑ t : ∀ j, T j, ‖σ (∏ j, a u j (t j))‖ := sum_comm
    _ ≤ ∑ _u : U, (1 : ℝ) := sum_le_sum fun u _ ↦ tuple_mass (a u) σ (ha u)
    _ ≤ _ := by simpa using (show (Fintype.card U : ℝ) ≤ (Z : ℝ) ^ m by exact_mod_cast hu)

/-- The clearing factor is common to every translation. `glue` is the
linear gluing operator at `N`, whose own sum is never averaged here. -/
theorem cleared_expansion {D E : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] {Z : ℕ} (hZ : 0 < Z) (m : ℕ)
    (a : U → ∀ j, T j → ℂ) (v : (∀ j, T j) → D) (glue : D →ₗ[ℂ] E) (c₀ : ℂ) :
    (∑ u, c₀ • glue (∑ t, (∏ j, a u j (t j)) • v t)) =
      (c₀ * ((Z : ℂ) ^ (2 * m))⁻¹) • glue (∑ t, cleared Z m a t • v t) := by
  have hz : (Z : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hZ.ne')
  simp only [cleared, mul_smul, ← Finset.smul_sum, ← map_sum, ← map_smul]
  rw [inv_smul_smul₀ hz, sum_comm]
  simp only [sum_smul]

/-- Convert the exponent to the one used in the comparison proposition. -/
theorem translation_exponent (M f d m : ℕ) :
    (((M : ℝ) ^ f) ^ (d ^ 2)) ^ (3 * m) = (M : ℝ) ^ (3 * f * m * d ^ 2) := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

end Colmez.Seesaw
