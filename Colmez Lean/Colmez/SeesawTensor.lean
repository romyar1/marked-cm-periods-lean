import Colmez.SeesawAssembly
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensoring the local pair expansions

The scalar of every pair is fixed before choosing the compact points.
Individual coefficient families need only exist on the cut. Expanding
the multilinear map and commuting the common gluing map with a finite
sum gives the local tensor identity used in the comparison theorem.
-/

noncomputable section

namespace Colmez.Seesaw

variable {J : Type*} [Fintype J] [DecidableEq J] {T : J → Type*} [∀ j, Fintype (T j)]
    {M : J → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)]
    {A D : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup D] [Module ℂ D]
    {F : ℕ → Type*} (Ω : ∀ j, Finset (F j)) (l : List ℕ) (y₀ : ∀ j, F j)
    {Z : ℕ} (tensor : PiTensorProduct ℂ M →ₗ[ℂ] D) (glue : A →ₗ[ℂ] D)
    (v : (∀ j, T j) → A) (w : ∀ j, T j → M j)
    (hw : ∀ t, tensor (PiTensorProduct.tprod ℂ (fun j ↦ w j (t j))) = glue (v t))
    (c : J → ℂ) (x : (∀ j, F j) → ∀ j, M j)
    (hp : ∀ y, OnCut Ω l y₀ y → ∀ j, ∃ p : T j → ℂ,
      (∀ t, IsIntegral ℤ ((Z : ℂ)^4 * p t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (p t)‖ ≤ 1) ∧
      x y j = c j • ∑ t, p t • w j t)

include hw hp in
/-- Choose all coefficients simultaneously on the cut. Individual
expansions and the pure tensor gluing rule suffice. -/
theorem pair_tensor_expansion :
    ∃ a : (∀ j, F j) → ∀ j, T j → ℂ, ∀ y, OnCut Ω l y₀ y →
      tensor (PiTensorProduct.tprod ℂ (x y)) = (∏ j, c j) • glue (∑ t, (∏ j, a y j (t j)) • v t) ∧
      (∀ j t, IsIntegral ℤ ((Z : ℂ)^4 * a y j t)) ∧
      ∀ (σ : ℂ →+* ℂ) j, ∑ t, ‖σ (a y j t)‖ ≤ 1 := by
  classical
  let a := fun y j ↦ if h : OnCut Ω l y₀ y then (hp y h j).choose else 0
  refine ⟨a, fun y hy ↦ ?_⟩
  have ha (j) : (∀ t, IsIntegral ℤ ((Z : ℂ)^4 * a y j t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (a y j t)‖ ≤ 1) ∧
      x y j = c j • ∑ t, a y j t • w j t := by
    simpa [a, hy] using (hp y hy j).choose_spec
  refine ⟨?_, fun j ↦ (ha j).1, fun σ j ↦ (ha j).2.1 σ⟩
  have hx : x y = fun j ↦ c j • ∑ t, a y j t • w j t := funext fun j ↦ (ha j).2.2
  let P := tensor.compMultilinearMap (PiTensorProduct.tprod ℂ)
  have hP (t) : P (fun j ↦ w j (t j)) = glue (v t) := hw t
  change P (x y) = _
  rw [hx, P.map_smul_univ, P.map_sum (fun j t ↦ a y j t • w j t), map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [P.map_smul_univ (fun j ↦ a y j (t j)) (fun j ↦ w j (t j)), hP]
  exact (map_smul glue (∏ j, a y j (t j)) (v t)).symm

include hw hp in
/-- The integral tensor lemma on a compact cut, from the individual
pair estimates. No coefficients are required away from the cut. -/
theorem integral_cut_of_pairs {m : ℕ} (hZ : 0 < Z) (hlen : l.length ≤ m)
    (hΩ : ∀ j ∈ l, (Ω j).card ≤ Z) (hm : 2 * Fintype.card J = m) :
    ∃ b : (∀ j, T j) → ℂ, (∀ t, IsIntegral ℤ (b t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (b t)‖ ≤ (Z : ℝ) ^ (3 * m)) ∧
      cutSum Ω (fun y ↦ tensor (PiTensorProduct.tprod ℂ (x y))) l y₀ =
        ((∏ j, c j) * ((Z : ℂ) ^ (2 * m))⁻¹) • glue (∑ t, b t • v t) := by
  obtain ⟨a, ha⟩ := pair_tensor_expansion Ω l y₀ tensor glue v w hw c x hp
  exact integral_cut_expansion Ω l y₀ hZ hlen hΩ hm (fun y ↦ tensor (PiTensorProduct.tprod ℂ (x y))) v glue
    (∏ j, c j) a ha

end Colmez.Seesaw
