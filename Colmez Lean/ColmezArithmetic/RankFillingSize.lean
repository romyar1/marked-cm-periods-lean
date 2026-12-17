import ColmezArithmetic.RankFillingGrowth
import ColmezArithmetic.SeparationDiscr

/-!
# Degree, root discriminant and rank bounds for the filling

The bottom degree and discriminant are fixed. The cyclotomic
different and the count of marked places bound both varying
quantities by x¹⁴, uniformly over realizations of the stage.
-/
noncomputable section
open NumberField New SharedLean.CM Filter
open scoped Classical
namespace Colmez.ChosenBottom
open Scales

variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
  {η : E →ₐ[ℚ] ℂ} (a : ChosenBottom S η)

structure FillingRoom (x : ℕ) : Prop extends FillingSize a.Q x where
  degree : Fintype.card (InfinitePlace a.F) * a.Q ≤ x
  discr : (NumberField.discr a.F).natAbs * a.Q ≤ x

theorem fillingRoom : ∀ᶠ x in atTop, a.FillingRoom x := by
  filter_upwards [fillingSize a.Q_pos,
    eventually_ge_atTop (Fintype.card (InfinitePlace a.F) * a.Q),
    eventually_ge_atTop ((discr a.F).natAbs * a.Q)] with x h hF hD
  exact ⟨h,hF,hD⟩

namespace Stage
variable {a} {x : ℕ} (s : a.Stage x) (h : a.FillingRoom x) (hc : D x * A x = T x)

include h

include hc in
theorem filling_degree : s.f ≤ x ^ 14 := by
  have hf := (s.marks hc).2.2
  rw [mul_assoc, hc] at hf
  exact hf.trans ((Nat.mul_le_mul h.degree (T_sharp h.huge)).trans_eq (pow_succ' _ _).symm)

theorem filling_root : rootDiscr s.L ≤ (x : ℝ) ^ 14 := by
  have : NeZero (q a.Q x) := ⟨(q_pos a.Q_pos x).ne'⟩
  apply (stage_rootDiscr a.F s.L (n := q a.Q x)).trans
  rw [q, ← mul_assoc]
  exact_mod_cast (Nat.mul_le_mul h.discr (T_sharp h.huge)).trans_eq (pow_succ' _ _).symm

theorem filling_root_le : rootDiscr s.L ≤ (b a.Q x : ℝ) :=
  (s.filling_root h).trans (by exact_mod_cast h.toArchSize.bessel_small (by decide : 14 ≤ 399))

include hc

theorem filling_root_pow : (200 * ((s.f : ℝ) * k x) * rootDiscr s.L) ^ 1000 ≤
    (b a.Q x : ℝ) := by
  have hx := h.huge
  have h₁ : (200 : ℝ) ≤ x := by exact_mod_cast (show 200 ≤ x by omega)
  have h₂ : (s.f : ℝ) ≤ (x : ℝ)^14 := by exact_mod_cast s.filling_degree h hc
  have h₃ : (k x : ℝ) ≤ (x : ℝ)^6 := by exact_mod_cast (k_bounds (by omega : 4 ≤ x)).2
  have h₄ := s.filling_root h
  have hr := New.rootDiscr_pos s.L
  calc
    _ ≤ ((x : ℝ) * ((x : ℝ)^14 * (x : ℝ)^6) * (x : ℝ)^14)^1000 := by gcongr
    _ = ((x : ℝ)^35)^1000 := by rw [show (x : ℝ) * ((x : ℝ)^14 * (x : ℝ)^6) *
      (x : ℝ)^14 = (x : ℝ)^35 by ring]
    _ ≤ _ := by rw [← pow_mul]; exact_mod_cast h.growth

theorem filling_finrank {r : ℕ} (hr : 2 * r + 2 = m x) :
    (r + 1) * Module.finrank ℚ s.L ≤ 2 ^ (2 * r) := by
  have h₁ := h.toFillingSize.f_thousand (s.filling_degree h hc)
  have h₂ := h.toArchSize.bessel_large
  have h₃ := m_le_x (by have := h.huge; omega : 4 ≤ x)
  have h₄ : b a.Q x ^ 6 ≤ 2 ^ r := by exact_mod_cast h.toFillingSize.power_base a.Q_pos hr
  have h₅ := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans h₄
  rw [finrank_eq_two_mul_card_infinitePlace, mul_comm 2 r, pow_mul, sq]
  change (r + 1) * (2 * s.f) ≤ _
  exact Nat.mul_le_mul (by omega) (by omega)

end Stage
end Colmez.ChosenBottom
