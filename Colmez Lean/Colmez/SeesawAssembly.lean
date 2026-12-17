import Colmez.SeesawComparison

/-!
# From pairwise expansions on the compact cut to the arithmetic comparison

We first turn the nested dependent sums into a finite family of genuine
cut tuples. This allows the local lattice and denominator inputs to be
assumed only on the compact tuples. We then assemble the common scalar,
joint invariance, the integral coefficients, the conjugate mass bound,
and the class-sum comparison, in that order.
-/

noncomputable section

open Function Finset MeasureTheory
open scoped InnerProductSpace

namespace Colmez.Seesaw

universe u v

variable {F : ℕ → Type u}

def OnCut (Ω : ∀ j, Finset (F j)) (l : List ℕ) (y₀ y : ∀ j, F j) : Prop :=
  (∀ j ∈ l, y j ∈ Ω j) ∧ ∀ j ∉ l, y j = y₀ j

/-- The indexing type records one choice for each summation. Entries
outside the list, in particular the initial class, are unchanged. -/
theorem cutTuples (Ω : ∀ j, Finset (F j)) {Z : ℕ} (l : List ℕ)
    (hΩ : ∀ j ∈ l, (Ω j).card ≤ Z) :
    ∃ (U : Type u) (_ : Fintype U) (fill : U → (∀ j, F j) → (∀ j, F j)),
      Fintype.card U ≤ Z ^ l.length ∧ (∀ u y, OnCut Ω l y (fill u y)) ∧
      ∀ {D : Type v} [AddCommGroup D] (d : (∀ j, F j) → D) (y : ∀ j, F j),
        cutSum Ω d l y = ∑ u, d (fill u y) := by
  classical
  induction l with
  | nil =>
    refine ⟨PUnit, inferInstance, fun _ y ↦ y, by simp, ?_, ?_⟩
    · simp [OnCut]
    · intro D _ d y
      simp [cutSum]
  | cons j l ih =>
    obtain ⟨U, hU, fill, hcard, hon, hsum⟩ := ih (fun i hi ↦ hΩ i (List.mem_cons_of_mem _ hi))
    refine ⟨(↥(Ω j) × U), inferInstance, fun t y ↦ fill t.2 (update y j t.1.val), ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_coe, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (hΩ j (by simp)) hcard
    · intro t y
      dsimp only
      obtain ⟨hin, hout⟩ := hon t.2 (update y j t.1.val)
      constructor
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | h
        · by_cases h : i ∈ l
          · exact hin i h
          rw [hout _ h, update_self]
          exact t.1.property
        · exact hin i h
      · intro i hi
        have hi' := not_or.mp (mt List.mem_cons.mpr hi)
        rw [hout _ hi'.2, update_of_ne hi'.1]
    · intro D _ d y
      rw [cutSum, Fintype.sum_prod_type, ← Finset.sum_coe_sort]
      exact sum_congr rfl fun _ _ ↦ hsum d _

variable {J : Type*} [Fintype J] [DecidableEq J] {T : J → Type*} [∀ j, Fintype (T j)]
    {D E : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]

/-- A common scalar times a glued sum with integral coefficients. The
exponent uses the actual number of summed indices, bounded by `m`. -/
theorem integral_cut_expansion (Ω : ∀ j, Finset (F j)) (l : List ℕ) (y₀ : ∀ j, F j)
    {Z m : ℕ} (hZ : 0 < Z) (hlen : l.length ≤ m) (hΩ : ∀ j ∈ l, (Ω j).card ≤ Z)
    (hm : 2 * Fintype.card J = m) (d : (∀ j, F j) → D) (v : (∀ j, T j) → E)
    (glue : E →ₗ[ℂ] D) (c₁ : ℂ) (a : (∀ j, F j) → ∀ j, T j → ℂ)
    (hloc : ∀ y, OnCut Ω l y₀ y →
      d y = c₁ • glue (∑ t, (∏ j, a y j (t j)) • v t) ∧
      (∀ j t, IsIntegral ℤ ((Z : ℂ) ^ 4 * a y j t)) ∧
      ∀ (σ : ℂ →+* ℂ) j, ∑ t, ‖σ (a y j t)‖ ≤ 1) :
    ∃ (c : (∀ j, T j) → ℂ), (∀ t, IsIntegral ℤ (c t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (c t)‖ ≤ (Z : ℝ) ^ (3 * m)) ∧
      cutSum Ω d l y₀ = (c₁ * ((Z : ℂ) ^ (2 * m))⁻¹) • glue (∑ t, c t • v t) := by
  obtain ⟨U, hU, fill, hcard, hon, hsum⟩ := cutTuples Ω l hΩ
  have hu := hcard.trans (Nat.pow_le_pow_right hZ hlen)
  let b : U → ∀ j, T j → ℂ := fun u ↦ a (fill u y₀)
  have h (u : U) := hloc _ (hon u y₀)
  refine ⟨cleared Z m b, cleared_integral hm b (fun u ↦ (h u).2.1),
    fun σ ↦ cleared_mass hu b σ (fun u ↦ (h u).2.2 σ), ?_⟩
  rw [hsum]
  exact (sum_congr rfl fun u _ ↦ (h u).1).trans (cleared_expansion hZ m b v glue c₁)

variable {R : ℕ → Type*} {V H B X C : Type*}
    [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace X] [Fintype C]

/-- The common scalar and the arithmetic class sum. The input on the
terminal pairing is unrestricted, while the local lattice expansion is
required only on the compact cut. The nonzero lower image may be obtained
from `lower_nonzero`. No nonvanishing is imposed on either scalar, and
there is no class invariance assumption on an individual summand. -/
theorem arithmetic_comparison {m Z : ℕ} (hm : 0 < m) (hZ : 0 < Z)
    (Ω : ∀ j, Finset (F j)) (hΩ : ∀ j ∈ List.range' 1 (m-1), (Ω j).card ≤ Z)
    (index : ℕ → ℂ) (I : ℕ → (∀ j, R j) → (∀ j, F j) → V → H → ℂ)
    (fiber : ∀ j, (∀ k, R k) → (∀ k, F k) → V → H → R j → F j → ℂ)
    (P : Submodule ℂ V) (d : (∀ j, F j) → D) (eval : D →ₗ[ℂ] V →ₗ[ℂ] H)
    (hcoset : ∀ j, 0 < j → j < m → CosetRule Ω index I fiber P j)
    (hone : ∀ j, 0 < j → j < m → ∀ ξ y φ z u t,
      fiber j ξ y φ z u t = index j * I (j+1) (update ξ j u) (update y j t) φ z)
    (aTop : (∀ j, R j) → ℂ)
    (htop : ∀ ξ y φ z, I m ξ y φ z = aTop ξ * ⟪z, eval (d y) φ⟫_ℂ)
    (ξ₀ : ∀ k, R k) (y₀ : ∀ k, F k) (L : V →ₗ[ℂ] H)
    (hzero : ∀ φ ∈ P, ∀ z, ⟪z, L φ⟫_ℂ = index 0 * I 1 ξ₀ y₀ φ z)
    (hpos : ∃ φ ∈ P, L φ ≠ 0)
    (A : B → Module.End ℂ D) (p : B → ∀ j, Equiv.Perm (F j))
    (hp : ∀ b j, ∀ t, t ∈ Ω j ↔ p b j t ∈ Ω j)
    (hy : ∀ b j, j ∉ List.range' 1 (m-1) → p b j (y₀ j) = y₀ j)
    (hd : ∀ b y, A b (d y) = d (fun j ↦ p b j (y j)))
    (hpairs : 2 * Fintype.card J = m)
    (v : (∀ j, T j) → E) (glue : E →ₗ[ℂ] D) (c₁ : ℂ) (a : (∀ j, F j) → ∀ j, T j → ℂ)
    (hloc : ∀ y, OnCut Ω (List.range' 1 (m-1)) y₀ y →
      d y = c₁ • glue (∑ t, (∏ j, a y j (t j)) • v t) ∧
      (∀ j t, IsIntegral ℤ ((Z : ℂ) ^ 4 * a y j t)) ∧
      ∀ (σ : ℂ →+* ℂ) j, ∑ t, ‖σ (a y j t)‖ ≤ 1)
    (μ : Measure X) [IsFiniteMeasure μ] (q : X → C) (rep : C → X)
    (hq : ∀ c, MeasurableSet {x | q x = c}) (volIndex : ℝ)
    (hmass : ∀ c, volIndex * μ.real {x | q x = c} = 1)
    (K : V → X → D → H) (hreal : ∀ w φ, eval w φ = volIndex • ∫ x, K φ x w ∂μ)
    (hequiv : ∀ φ x, ∃ b, ∀ w, K φ x w = K φ (rep (q x)) (A b w)) :
    ∃ (c : (∀ j, T j) → ℂ) (cₛₛ : ℂ), cₛₛ ≠ 0 ∧
      (∀ t, IsIntegral ℤ (c t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (c t)‖ ≤ (Z : ℝ) ^ (3 * m)) ∧
      let w := glue (∑ t, c t • v t)
      (∀ b, A b w = w) ∧ (∀ φ, eval w φ = ∑ r, K φ (rep r) w) ∧
      ∀ φ ∈ P, L φ = cₛₛ • ∑ r, K φ (rep r) w := by
  let l := List.range' 1 (m-1)
  have hl : l.length ≤ m := by simp [l]
  obtain ⟨c, hc, hbound, hexp⟩ := integral_cut_expansion Ω l y₀ hZ hl hΩ hpairs
    d v glue c₁ a hloc
  obtain ⟨c₀, hcut⟩ := cut_identity Ω index I fiber P d eval hm hcoset hone aTop htop
    ξ₀ y₀ L hzero
  let w := glue (∑ t, c t • v t)
  have hinv (b : B) := cutSum_invariant Ω d l y₀ (A b) (p b) (hp b) (hy b) (hd b)
  obtain ⟨hne, hfix, hcomp⟩ := compare_glued P L eval (cutSum Ω d l y₀) w A hinv hpos
    hcut hexp
  have hclass (φ : V) : eval w φ = ∑ r, K φ (rep r) w := by
    rw [hreal]
    apply integral_class_sum μ q hq volIndex hmass
    intro x
    obtain ⟨b, hb⟩ := hequiv φ x
    rw [hb, hfix]
  refine ⟨c, _, hne, hc, hbound, hfix, hclass, ?_⟩
  intro φ hφ
  exact (hcomp φ hφ).trans (congrArg (_ • ·) (hclass φ))

end Colmez.Seesaw
