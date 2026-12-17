import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Descent over the compact cosets in §6

Real arguments and finite arguments have distinct types at every stage.
A cut is an iterated sum over a finite product, written with dependent
updates so it works inside the recursion. The integration constant in a
single step is chosen for a real profile *before* the integrand, the source
vector, the terminal test, and all earlier finite arguments are supplied.
-/

noncomputable section

open Function Finset MeasureTheory
open scoped InnerProductSpace

namespace Colmez.Seesaw

variable {X Y : ℕ → Type*} {V Z D : Type*}
    [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [AddCommGroup D] [Module ℂ D]

/-- The nested finite sums over the indicated coordinates in the tuple. -/
def cutSum (Ω : ∀ j, Finset (Y j)) (d : (∀ j, Y j) → D) :
    List ℕ → (∀ j, Y j) → D
  | [], y => d y
  | j :: l, y => ∑ t ∈ Ω j, cutSum Ω d l (update y j t)

section Invariance

omit [Module ℂ D] in
/-- The entries that are summed out do not depend on the initial tuple. -/
theorem cutSum_congr (Ω : ∀ j, Finset (Y j)) (d : (∀ j, Y j) → D)
    (l : List ℕ) {y y' : ∀ j, Y j} (hy : ∀ j ∉ l, y j = y' j) :
    cutSum Ω d l y = cutSum Ω d l y' := by
  induction l generalizing y y' with
  | nil => rw [show y = y' from funext fun j ↦ hy j (by simp)]
  | cons j l ih =>
    rw [cutSum, cutSum]
    apply sum_congr rfl
    intro t _
    apply ih
    intro k hk
    by_cases hkj : k = j
    · subst k; simp
    · rw [update_of_ne hkj, update_of_ne hkj]
      exact hy k (by simp [hkj, hk])

/-- Joint invariance of the tensor after summation. Individual summands
may be moved nontrivially by a level element. -/
theorem cutSum_invariant (Ω : ∀ j, Finset (Y j)) (d : (∀ j, Y j) → D)
    (l : List ℕ) (y : ∀ j, Y j) (A : Module.End ℂ D) (p : ∀ j, Equiv.Perm (Y j))
    (hp : ∀ j, ∀ t, t ∈ Ω j ↔ p j t ∈ Ω j)
    (hy : ∀ j ∉ l, p j (y j) = y j)
    (hd : ∀ z, A (d z) = d (fun j ↦ p j (z j))) :
    A (cutSum Ω d l y) = cutSum Ω d l y := by
  have aux (k : List ℕ) (z : ∀ j, Y j) :
      A (cutSum Ω d k z) = cutSum Ω d k (fun j ↦ p j (z j)) := by
    induction k generalizing z with
    | nil => exact hd z
    | cons j k ih =>
      rw [cutSum, map_sum, cutSum]
      refine sum_equiv (p j) (hp j) ?_
      intro t _
      rw [ih]
      congr 1
      funext i
      by_cases h : i = j
      · subst i; simp
      · simp [h]
  exact (aux l y).trans (cutSum_congr Ω d l hy)

end Invariance

/-- The one-step integration principle. `fiber` is the integral over the
Bessel subgroup, whereas `I` integrates over the quotient by its rational
points. The profile `a` is common to the entire family. -/
def CosetRule (Ω : ∀ j, Finset (Y j)) (index : ℕ → ℂ)
    (I : ℕ → (∀ j, X j) → (∀ j, Y j) → V → Z → ℂ)
    (fiber : ∀ j, (∀ k, X k) → (∀ k, Y k) → V → Z → X j → Y j → ℂ)
    (P : Submodule ℂ V) (j : ℕ) : Prop :=
  ∀ a : X j → ℂ, ∃ κ : ℂ, ∀ ξ y φ, φ ∈ P → ∀ z (b : Y j → ℂ),
    (∀ u t, t ∈ Ω j → fiber j ξ y φ z u t = index j * (a u * b t)) →
    I j ξ y φ z = κ * ∑ t ∈ Ω j, b t

omit [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] in
/-- Derive the rule directly from disintegration into the compact cosets.
The inverse class mass cancels the index of the transposed lift. The
general adelic version is supplied separately by the Axiom Math adapter. -/
theorem cosetRule_of_integral (Ω : ∀ j, Finset (Y j)) (index : ℕ → ℂ)
    (I : ℕ → (∀ j, X j) → (∀ j, Y j) → V → Z → ℂ)
    (fiber : ∀ j, (∀ k, X k) → (∀ k, Y k) → V → Z → X j → Y j → ℂ)
    (P : Submodule ℂ V) (j : ℕ) [MeasurableSpace (X j)] (μ : Measure (X j))
    (hi : index j ≠ 0)
    (h : ∀ ξ y φ, φ ∈ P → ∀ z, I j ξ y φ z =
      ∫ u, ∑ t ∈ Ω j, (index j)⁻¹ * fiber j ξ y φ z u t ∂μ) :
    CosetRule Ω index I fiber P j := by
  intro a
  refine ⟨∫ u, a u ∂μ, ?_⟩
  intro ξ y φ hφ z b hf
  rw [h ξ y φ hφ, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_sum]
  exact sum_congr rfl fun t ht ↦ by rw [hf u t ht, inv_mul_cancel_left₀ hi]

section Descent

variable (Ω : ∀ j, Finset (Y j)) (index : ℕ → ℂ)
    (I : ℕ → (∀ j, X j) → (∀ j, Y j) → V → Z → ℂ)
    (fiber : ∀ j, (∀ k, X k) → (∀ k, Y k) → V → Z → X j → Y j → ℂ)
    (P : Submodule ℂ V)
    (d : (∀ j, Y j) → D) (C : D →ₗ[ℂ] V →ₗ[ℂ] Z)

/-- Backwards induction from the unrestricted top pairing. No pairing is
ever divided by its value. The assertion works for a zero source vector,
for a zero test, and for vanishing periods. -/
theorem descend {m : ℕ}
    (hcoset : ∀ j, 0 < j → j < m → CosetRule Ω index I fiber P j)
    (hone : ∀ j, 0 < j → j < m → ∀ ξ y φ z u t,
      fiber j ξ y φ z u t = index j * I (j+1) (update ξ j u) (update y j t) φ z)
    (aTop : (∀ j, X j) → ℂ)
    (htop : ∀ ξ y φ z, I m ξ y φ z = aTop ξ * ⟪z, C (d y) φ⟫_ℂ)
    (len j : ℕ) (hj : 0 < j) (hlen : j + len = m) :
    ∃ a : (∀ k, X k) → ℂ, ∀ ξ y φ, φ ∈ P → ∀ z,
      I j ξ y φ z = a ξ * ⟪z, C (cutSum Ω d (List.range' j len) y) φ⟫_ℂ := by
  induction len generalizing j with
  | zero =>
    rw [Nat.add_zero] at hlen
    subst j
    exact ⟨aTop, fun ξ y φ _ z ↦ htop ξ y φ z⟩
  | succ len ih =>
    obtain ⟨a, ha⟩ := ih (j+1) (by omega) (by omega)
    have hκ (ξ : ∀ k, X k) := hcoset j hj (by omega) (fun u ↦ a (update ξ j u))
    refine ⟨fun ξ ↦ (hκ ξ).choose, ?_⟩
    intro ξ y φ hφ z
    rw [List.range'_succ, cutSum, map_sum, LinearMap.sum_apply, inner_sum]
    apply (hκ ξ).choose_spec ξ y φ hφ z
    intro u t _
    rw [hone j hj (by omega), ha _ _ _ hφ]

/-- Equation (cut-sum), including equality of the full vectors obtained
by testing at every terminal form. Only the initial argument is fixed. -/
theorem cut_identity {m : ℕ} (hm : 0 < m)
    (hcoset : ∀ j, 0 < j → j < m → CosetRule Ω index I fiber P j)
    (hone : ∀ j, 0 < j → j < m → ∀ ξ y φ z u t,
      fiber j ξ y φ z u t = index j * I (j+1) (update ξ j u) (update y j t) φ z)
    (aTop : (∀ j, X j) → ℂ)
    (htop : ∀ ξ y φ z, I m ξ y φ z = aTop ξ * ⟪z, C (d y) φ⟫_ℂ)
    (ξ₀ : ∀ k, X k) (y₀ : ∀ k, Y k) (L : V →ₗ[ℂ] Z)
    (hzero : ∀ φ ∈ P, ∀ z, ⟪z, L φ⟫_ℂ = index 0 * I 1 ξ₀ y₀ φ z) :
    ∃ c₀ : ℂ, ∀ φ ∈ P, L φ = c₀ • C (cutSum Ω d (List.range' 1 (m-1)) y₀) φ := by
  obtain ⟨a, ha⟩ := descend Ω index I fiber P d C hcoset hone aTop htop
    (m-1) 1 (by omega) (by omega)
  refine ⟨index 0 * a ξ₀, ?_⟩
  intro φ hφ
  apply ext_inner_left ℂ
  intro z
  rw [hzero _ hφ, ha _ _ _ hφ, inner_smul_right, mul_assoc]

end Descent

end Colmez.Seesaw
