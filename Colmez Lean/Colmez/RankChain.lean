import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Injectivity by moving a descent through the triangle (§5)

The two local inputs are injectivity of each first lift on the principal
level with its adjoint descent, and the four-node exchange identities. The
proof keeps the source and target types of every arrow distinct. No
nonvanishing hypothesis is needed for the scalar on the right of an exchange.
-/

noncomputable section

open scoped InnerProductSpace
open Finset

namespace Colmez.RankChain

section First

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y] [InnerProductSpace ℂ Z]

/-- The adjoint identity of the two opposite spaces converts injectivity
of the stable first lift into injectivity of descent after that lift. -/
theorem first_descent (S : Submodule ℂ X) (U : X →ₗ[ℂ] Y) (D : Y →ₗ[ℂ] Z) (e : X → Z)
    (hu : Set.InjOn U S) (hadj : ∀ x y, ⟪x, U y⟫_ℂ = ⟪D x, e y⟫_ℂ) :
    Set.InjOn (D.comp U) S := by
  intro x hx y hy he
  have hzero : D (U (x - y)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]
    exact he
  have h := hadj (U (x - y)) (x - y)
  rw [hzero, inner_zero_left, inner_self_eq_zero, map_sub, sub_eq_zero] at h
  exact hu hx hy h

end First

section Triangle

variable {K : Type*} [Field K] {V : ℕ → ℕ → Type*}
  [∀ i l, AddCommGroup (V i l)] [∀ i l, Module K (V i l)]
  (U : ∀ i l, V i l →ₗ[K] V i (l+1))
  (D : ∀ i l, V i (l+1) →ₗ[K] V (i+1) l)

/-- The horizontal composite at row `i`, starting at the left boundary. -/
def forward (i : ℕ) : (s : ℕ) → V i 0 →ₗ[K] V i s
  | 0 => LinearMap.id
  | s + 1 => (U i s).comp (forward i s)

/-- The exchange relation after division by the nonzero group order on
the left. The scalar is common to all source vectors. -/
def Exchanges (m : ℕ) : Prop :=
  ∀ i l, i + l + 2 ≤ m → ∃ c : K, ∀ x,
    U (i+1) l (D i l x) = c • D i (l+1) (U i (l+1) x)

theorem exchanges_of_orders {m : ℕ}
    (he : ∀ i l, i + l + 2 ≤ m → ∃ a b : K, a ≠ 0 ∧ ∀ x,
      a • U (i+1) l (D i l x) = b • D i (l+1) (U i (l+1) x)) :
    Exchanges U D m := by
  intro i l hl
  obtain ⟨a, b, ha, hab⟩ := he i l hl
  refine ⟨a⁻¹ * b, fun x ↦ ?_⟩
  rw [mul_smul, ← hab, inv_smul_smul₀ ha]

/-- A descent moves past a chain of any admissible length. -/
theorem move_descent {m : ℕ} (he : Exchanges U D m) {i s : ℕ} (hs : i + s + 1 ≤ m) :
    ∃ c : K, ∀ y, forward U (i+1) s (D i 0 (U i 0 y)) =
      c • D i s (forward U i (s+1) y) := by
  induction s with
  | zero => exact ⟨1, by simp [forward]⟩
  | succ s ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    obtain ⟨b, hb⟩ := he i s (by omega)
    refine ⟨a * b, fun y ↦ ?_⟩
    change U (i+1) s (forward U (i+1) s (D i 0 (U i 0 y))) =
      (a * b) • D i (s+1) (U i (s+1) (forward U i (s+1) y))
    rw [ha, map_smul, hb, mul_smul]

/-- Proposition `prop:chain` from the first descents, principal-level
invariance and exchange squares. Every row is treated at once. -/
theorem forward_injective {m : ℕ} (S : ∀ i, Submodule K (V i 0))
    (he : Exchanges U D m)
    (hlevel : ∀ i, i < m → ∀ y ∈ S i, D i 0 (U i 0 y) ∈ S (i+1))
    (hfirst : ∀ i, i < m → Set.InjOn ((D i 0).comp (U i 0)) (S i))
    {i s : ℕ} (hs : i + s ≤ m) : Set.InjOn (forward U i s) (S i) := by
  induction s generalizing i with
  | zero => exact fun _ _ _ _ h ↦ h
  | succ s ih =>
    obtain ⟨c, hc⟩ := move_descent U D he (i := i) (s := s) (by omega)
    intro y hy z hz hyz
    apply hfirst i (by omega) hy hz
    apply ih (i := i+1) (by omega) (hlevel i (by omega) y hy) (hlevel i (by omega) z hz)
    rw [hc, hc, hyz]

/-- Include the index at every horizontal arrow. -/
def weighted (w : ℕ → K) (i : ℕ) : (s : ℕ) → V i 0 →ₗ[K] V i s
  | 0 => LinearMap.id
  | s + 1 => (w s • U i s).comp (weighted w i s)

theorem weighted_eq (w : ℕ → K) (i s : ℕ) (x : V i 0) :
    weighted U w i s x = (∏ l ∈ range s, w l) • forward U i s x := by
  induction s with
  | zero => simp [weighted, forward]
  | succ s ih =>
    rw [weighted, forward, LinearMap.comp_apply, LinearMap.smul_apply, ih,
      map_smul, smul_smul, prod_range_succ, mul_comm (w s), LinearMap.comp_apply]

/-- Nonzero principal indices and the final compact realization preserve
the injectivity proved on the original principal subspace. -/
theorem weighted_injective {i s : ℕ} (w : ℕ → K) (hw : ∀ l < s, w l ≠ 0)
    (S : Submodule K (V i 0)) (hf : Set.InjOn (forward U i s) S)
    {Y : Type*} [AddCommGroup Y] [Module K Y] (e : V i s ≃ₗ[K] Y) :
    Set.InjOn (e.toLinearMap.comp (weighted U w i s)) S := by
  intro x hx y hy h
  have he := e.injective (show e (weighted U w i s x) = e (weighted U w i s y) from h)
  have hw' : (∏ l ∈ range s, w l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ hw l (mem_range.mp hl)
  rw [weighted_eq, weighted_eq] at he
  exact hf hx hy (smul_right_injective _ hw' he)

end Triangle

end Colmez.RankChain
