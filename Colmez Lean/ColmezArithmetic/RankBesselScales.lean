import ColmezArithmetic.RankStageSizes

/-!
# Scalar size tests for the real-place Bessel systems

All bounds use the rounded parameters. The logarithmic test follows
from 5 log b ≤ x and R ≥ x⁵, keeping the prescribed excess R⁷.
-/
noncomputable section
open Real
set_option exponentiation.threshold 500

namespace Colmez.Scales
variable {Q x : ℕ} (h : ArchSize Q x)

include h

theorem ArchSize.bessel_base : x ^ 399 ≤ b Q x := by
  apply Nat.le_of_mul_le_mul_left _ h.pos
  rw [← pow_succ']
  exact h.weight

theorem ArchSize.bessel_small {i : ℕ} (hi : i ≤ 399) : x ^ i ≤ b Q x :=
  (Nat.pow_le_pow_right h.pos hi).trans h.bessel_base

theorem ArchSize.bessel_rank : R x ≤ x ^ 6 := by
  have hx := h.large
  exact (R_bounds h.pos).2.trans ((Nat.mul_le_mul_right (x ^ 5)
    (by omega : 3 ≤ x)).trans_eq (pow_succ' _ _).symm)

theorem ArchSize.bessel_rank_min : x ≤ R x :=
  (Nat.le_self_pow (by decide : 5 ≠ 0) x).trans (R_bounds h.pos).1

theorem ArchSize.bessel_large : x ≤ b Q x :=
  (Nat.le_self_pow (by decide : 399 ≠ 0) x).trans h.bessel_base

theorem ArchSize.bessel_square : 7 * a Q x ≤ b Q x ^ 2 := by
  have hx := h.large
  rw [a, ← mul_assoc, sq]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right x (by omega : 7 ≤ x)).trans
    (by rw [← sq]; exact h.bessel_small (by decide)))

theorem ArchSize.bessel_eight : 8 * m x * R x ≤ b Q x := by
  have hx := h.large
  calc
    _ ≤ x * x * x^6 := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (m_le_x (by omega))) h.bessel_rank
    _ = x ^ 8 := by ring
    _ ≤ _ := h.bessel_small (by decide)

theorem ArchSize.bessel_linear :
    3 * (o Q x + R x ^ 8) + a Q x ≤ b Q x ^ 2 := by
  have hH := (height_upper (by have := h.large; omega : 8 ≤ x)).trans
    ((Nat.pow_le_pow_right h.pos (by decide : 48 ≤ 400)).trans h.weight)
  have ho := ArchSize.short_le_weight (Q := Q) (x := x)
  have hb := h.bessel_square
  omega

theorem ArchSize.bessel_charges :
    R x + k x + 3 * a Q x ≤ b Q x ^ 3 ∧ R x + 3 * a Q x + 1 ≤ b Q x ^ 4 ∧
    (R x + 1)^4 * (3 * a Q x + R x + 1 + 2 * m x ^ 2) ≤ b Q x ^ 5 := by
  have hx := h.large
  have hb := h.bessel_large
  have hr := h.bessel_rank
  have hk := (k_bounds (by omega : 4 ≤ x)).2
  have hw := (Nat.pow_le_pow_right h.pos (by decide : 6 ≤ 400)).trans h.weight
  have hM : m x ^ 2 ≤ a Q x := (Nat.pow_le_pow_left (m_le_x (by omega)) 2).trans
    ((Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 6)).trans hw)
  have h₁ : 1 ≤ x ^ 6 := one_le_pow₀ h.pos
  have h₂ := h.bessel_square
  have h₃ := Nat.pow_le_pow_right (by omega : 0 < b Q x) (by decide : 2 ≤ 3)
  have h₄ := Nat.pow_le_pow_right (by omega : 0 < b Q x) (by decide : 2 ≤ 4)
  refine ⟨by omega,by omega,?_⟩
  have h₅ : R x + 1 ≤ x ^ 7 := by
    have ht := Nat.mul_le_mul_right (x ^ 6) (by omega : 2 ≤ x)
    rw [← pow_succ'] at ht
    change 2 * x ^ 6 ≤ x ^ 7 at ht
    omega
  have h₆ : (R x + 1) ^ 4 ≤ b Q x := (Nat.pow_le_pow_left h₅ 4).trans
    (by rw [← pow_mul]; exact h.bessel_small (by decide))
  exact (Nat.mul_le_mul h₆ (by omega : 3 * a Q x + R x + 1 + 2 * m x ^ 2 ≤ b Q x ^ 4)).trans_eq
    (pow_succ' _ _).symm

theorem ArchSize.bessel_degree_gap : 10 * R x ^ 5 ≤ R x ^ 7 := by
  have hx := h.large
  have hr := h.bessel_rank_min
  rw [show 7 = 2 + 5 by decide, pow_add]
  exact Nat.mul_le_mul_right _ ((by omega : 10 ≤ R x).trans (Nat.le_self_pow (by decide) _))

theorem ArchSize.bessel_log (hx : 10 ^ 20 ≤ x) :
    10 ^ 21 * (((R x : ℝ) + k x) ^ 2 * log ((b Q x : ℝ)^3)) ^ 3 ≤ (R x : ℝ) ^ 7 := by
  have hL := h.upper
  have hL' : 0 ≤ L Q x := log_natCast_nonneg _
  have hlog : log ((b Q x : ℝ)^3) ≤ x := by
    rw [log_pow]
    change (↑(3 : ℕ) : ℝ) * L Q x ≤ _
    norm_num
    linarith
  have hk : (k x : ℝ) ≤ R x := by
    exact_mod_cast (show k x ≤ R x by have := m_pos x; unfold k; omega)
  have hmin : (x : ℝ)^5 ≤ R x := by exact_mod_cast (R_bounds h.pos).1
  have hc : (10 : ℝ)^21 * 64 ≤ (x : ℝ)^2 := by
    exact_mod_cast (show 10^21 * 64 ≤ x^2 by
      exact le_trans (by decide) (Nat.pow_le_pow_left hx 2))
  have hb : 1 ≤ (b Q x : ℝ) := by exact_mod_cast h.pos.trans h.bessel_large
  have hp : 0 ≤ log ((b Q x : ℝ)^3) := log_nonneg (one_le_pow₀ hb)
  calc
    _ ≤ 10 ^ 21 * (((R x : ℝ) + R x) ^ 2 * x) ^ 3 := by gcongr
    _ = (10 ^ 21 * 64) * (x : ℝ)^3 * (R x : ℝ)^6 := by ring
    _ ≤ (x : ℝ)^2 * (x : ℝ)^3 * (R x : ℝ)^6 := by gcongr
    _ = (x : ℝ)^5 * (R x : ℝ)^6 := by ring
    _ ≤ (R x : ℝ) * (R x : ℝ)^6 := by gcongr
    _ = _ := by ring

end Colmez.Scales
