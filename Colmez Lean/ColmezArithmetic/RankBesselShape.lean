import ColmezArithmetic.RankBesselDegree
import ColmezArithmetic.RankStageSteep

/-!
# Exact dimensions and room for the real-place gauge

The rounded string has m/2 negative directions. Its square is bounded
by x, so its seventh power still fits in the compact rank.
-/

noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez

namespace Scales

theorem bessel_shape_room {x n : ℕ} (hx : 10 ^ 20 ≤ x) (hn : 2 * n = m x) :
    10 ^ 9 * n ^ 3 + (3*n + 6) < k x ∧ n ^ 7 ≤ k x ∧ 10 ^ 8 < n := by
  have hm := m_square (by omega : 1 ≤ x)
  have hN : n ^ 2 ≤ x := by
    rw [← hn, mul_pow] at hm
    norm_num at hm
    omega
  have h₁ : n ≤ x := (by have := m_le_x (by omega : 4 ≤ x); omega)
  have h₂ : x^4 ≤ k x := by
    have hm' := m_le_x (by omega : 4 ≤ x)
    have hR := (R_bounds (by omega : 1 ≤ x)).1
    have h₃ : 2 * x ^ 4 ≤ x ^ 5 := (Nat.mul_le_mul_right _
      (by omega : 2 ≤ x)).trans_eq (pow_succ' _ _).symm
    have h₄ := Nat.le_self_pow (by decide : 4 ≠ 0) x
    unfold k
    omega
  refine ⟨lt_of_lt_of_le ?_ h₂,le_trans ?_ h₂,?_⟩
  · have h₃ : (10 ^ 9 + 10) * x ^ 3 ≤ x^4 := (Nat.mul_le_mul_right _
      (by omega : 10 ^ 9 + 10 ≤ x)).trans_eq (pow_succ' _ _).symm
    have h₄ := Nat.le_self_pow (by decide : 3 ≠ 0) x
    have h₅ := Nat.pow_le_pow_left h₁ 3
    omega
  · calc
      n ^ 7 = (n^2)^3 * n := by ring
      _ ≤ x ^ 3 * x := Nat.mul_le_mul (Nat.pow_le_pow_left hN 3) h₁
      _ = x ^ 4 := (pow_succ _ _).symm
  · by_contra! he
    have h₃ := Nat.pow_le_pow_left (show m x ≤ 2 * 10^8 by omega) 2
    omega

end Scales

namespace ChosenBottom.Stage
open Scales

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x)

theorem shape_n : 2 * (s.initialShape hx).n = m x := by
  rw [Shape.n]
  have := s.filling_length hx
  omega

theorem shape_k : (s.initialShape hx).k = k x := by
  change Fintype.card (Rows x 0) = _
  simp [Rows]

theorem shape_r : (s.initialShape hx).r = R x := by
  have h₁ := s.initial_shape_length hx
  have h₂ := lower_rank hx
  have h₃ := (k_bounds (by omega : 4 ≤ x)).1
  have h₄ := s.shape_k hx
  unfold Shape.k at h₄
  simp only [Shape.r, Shape.BesselIndex, SplitIndex, Shape.MiddleIndex,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

theorem shape_n_le : (s.initialShape hx).n ≤ m x := by
  have := s.shape_n hx
  omega

end ChosenBottom.Stage
end Colmez
