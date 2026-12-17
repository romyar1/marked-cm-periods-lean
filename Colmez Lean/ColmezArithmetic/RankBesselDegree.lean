import ColmezArithmetic.StageWindow

/-!
# Degree tests in the real Bessel construction

The factor from the power of three is at most a constant times the
rounded square root. Bounding it by the full power of two would lose
too much in the seventh-power excess test.
-/

noncomputable section
open New NumberField SharedLean.CM
open scoped Classical

namespace Colmez
namespace Scales

variable {x : ℕ}

theorem m_square (hx : 1 ≤ x) : x ≤ m x ^ 2 ∧ m x ^ 2 ≤ 4 * x := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hs := Real.sq_sqrt (show 0 ≤ (x : ℝ) by linarith)
  have hh := m_bounds hx'
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh.1 2
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hh.2 2
  rw [hs] at h₁
  rw [mul_pow, hs, show (2 : ℝ)^2 = 4 by norm_num] at h₂
  exact_mod_cast And.intro h₁ h₂

theorem T_sharp (hx : 10^20 ≤ x) : T x ≤ x ^ 13 := by
  have hm := m_pos x
  have hs : s x ≤ 22 * m x := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have h3 : 3 ^ Nat.log 3 (s x) ≤ 22 * m x := by
    by_cases h : s x = 0
    · simp [h]
      omega
    exact (Nat.pow_log_le_self 3 h).trans hs
  have hm₂ := (m_square (by omega : 1 ≤ x)).2
  calc
    T x = (m x ^ 2) ^ 11 * (3 ^ Nat.log 3 (s x) * 3 ^ 5) := by
      rw [T, m_pow, pow_add 3, ← pow_mul]
    _ ≤ (4*x)^11 * (22*x * 3^5) := by
      have := h3.trans (Nat.mul_le_mul_left 22 (m_le_x (by omega)))
      gcongr
    _ = (4^11 * 22 * 3^5) * x^12 := by ring
    _ ≤ x * x^12 := Nat.mul_le_mul_right _ (by omega)
    _ = x^13 := (pow_succ' _ _).symm

theorem T_floor (hx : 10^20 ≤ x) : 4000 * m x ≤ T x := by
  have hm := (m_square (by omega : 1 ≤ x)).1
  have hm' : 4000 ≤ m x ^ 21 := (show 4000 ≤ m x ^ 2 by omega).trans
    (Nat.pow_le_pow_right (m_pos x) (by decide))
  rw [T]
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
  rw [m_pow, show 22 = 21 + 1 by decide, pow_succ]
  exact Nat.mul_le_mul_right _ hm'

end Scales

namespace ChosenBottom.Stage
open Scales

variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} {a : ChosenBottom S η} {x : ℕ} (s : a.Stage x)

theorem bessel_degree (hx : 10^20 ≤ x) (hF : Fintype.card (InfinitePlace a.F) * a.Q ≤ x)
    (hc : D x * A x = T x) :
    4000 * m x ≤ s.f ∧ 3 * R x ^ 3 * s.f ≤ R x ^ 7 := by
  obtain ⟨hf,hf'⟩ := (s.marks hc).2
  refine ⟨(T_floor hx).trans hf, ?_⟩
  rw [mul_assoc, hc] at hf'
  have h₁ : s.f ≤ x ^ 14 :=
    hf'.trans ((Nat.mul_le_mul hF (T_sharp hx)).trans_eq (pow_succ' _ _).symm)
  have h₂ : 3 * s.f ≤ R x ^ 4 := by
    calc
      _ ≤ x * x^14 := Nat.mul_le_mul (by omega) h₁
      _ = x^15 := (pow_succ' _ _).symm
      _ ≤ x^(5 * 4) := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (R_bounds (by omega)).1 _
  calc
    _ = R x ^ 3 * (3 * s.f) := by ring
    _ ≤ R x ^ 3 * R x ^ 4 := Nat.mul_le_mul_left _ h₂
    _ = R x ^ 7 := (pow_add _ _ _).symm

end ChosenBottom.Stage
end Colmez
