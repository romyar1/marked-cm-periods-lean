import ColmezArithmetic.RankFillingSize

/-!
# Shape inequalities for the marked filling

The negative rank is exactly m/2. The ninth-power inequality
fits inside k, and k fits inside the marked field degree.
-/
noncomputable section
open NumberField New SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (h : a.FillingRoom x) (hc : D x * A x = T x)

include h

theorem filling_pow_chain :
    10^10 * (s.initialShape hx).n^4 ≤ (s.initialShape hx).n^6 ∧
    3 * (s.initialShape hx).n^6 + 12 ≤ (s.initialShape hx).n^7 ∧
    (s.initialShape hx).n^7 ≤ (s.initialShape hx).k := by
  obtain ⟨_,hb,hn⟩ := bessel_shape_room h.huge (s.shape_n hx)
  rw [s.shape_k hx]
  set n := (s.initialShape hx).n
  refine ⟨?_,?_,hb⟩
  · have h₁ : 10 ^ 10 ≤ n ^ 2 := (show 10 ^ 10 ≤ (10 ^ 8 : ℕ) ^ 2 by decide).trans
      (Nat.pow_le_pow_left hn.le 2)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (pow_add n 2 4).symm
  · have h₁ : 1 ≤ n ^ 6 := one_le_pow₀ (by omega)
    have h₂ : 15 * n ^ 6 ≤ n ^ 7 := (Nat.mul_le_mul_right (n ^ 6) (by omega : 15 ≤ n)).trans_eq
      (pow_succ' _ _).symm
    omega

theorem filling_rank_large : 10 ^ 5 ≤ (s.initialShape hx).ϱ := by
  have h₁ := (bessel_shape_room h.huge (s.shape_n hx)).2.2
  unfold Shape.n at h₁
  omega

theorem filling_k_lower : 1000 * (2 * (s.initialShape hx).ϱ + 2) ^ 9 ≤
    (s.initialShape hx).k := by
  rw [s.filling_length hx, s.shape_k hx]
  exact power_nine h.huge

theorem filling_k_linear : 1000 * (2 * (s.initialShape hx).ϱ + 2) ≤
    (s.initialShape hx).k :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 9 ≠ 0) _)) (s.filling_k_lower hx h)

theorem filling_k_b : ((s.initialShape hx).k : ℝ) ≤ b a.Q x := by
  rw [s.shape_k hx]
  exact_mod_cast (k_bounds (by omega : 4 ≤ x)).2.trans (h.toArchSize.bessel_small (by decide))

theorem filling_r_b : (((s.initialShape hx).ϱ + 1 : ℕ) : ℝ) ≤ b a.Q x := by
  have h₁ := s.filling_length hx
  have h₂ := m_le_x (by omega : 4 ≤ x)
  have h₃ := h.toArchSize.bessel_large
  exact_mod_cast (show (s.initialShape hx).ϱ + 1 ≤ b a.Q x by omega)

include hc

theorem filling_k_f : (s.initialShape hx).k ≤ s.f := by
  rw [s.shape_k hx]
  exact (k_le_T h.huge).trans (s.marks hc).2.1

theorem filling_f_b : (s.f : ℝ) ≤ (b a.Q x : ℝ) / 1000 := by
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact_mod_cast h.toFillingSize.f_thousand (s.filling_degree h hc)

end Colmez.ChosenBottom.Stage
