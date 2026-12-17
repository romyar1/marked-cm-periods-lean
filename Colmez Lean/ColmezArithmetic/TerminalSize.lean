import ColmezArithmetic.SeparationSize

/-!
# Uniform terminal rank and weight bounds

In the range of the archimedean estimates, all rows fit in b and
the lift characters through the last row have weight at most 2b.
-/
set_option exponentiation.threshold 500
namespace Colmez.Scales.ArchSize
variable {Q x : ℕ} (h : ArchSize Q x)
include h

theorem terminal_scale : x ^ 399 ≤ b Q x := by
  apply Nat.le_of_mul_le_mul_left _ h.pos
  rw [← pow_succ']
  exact h.weight

theorem terminal_offset : o Q x ≤ b Q x := by
  have hx : x ≤ Y x := (Nat.le_self_pow (by decide : 400 ≠ 0) x).trans h.lower
  apply Nat.le_of_mul_le_mul_right _ (Y_pos x)
  exact (Nat.div_mul_le_self (a Q x) (Y x)).trans
    (by rw [a, Nat.mul_comm (b Q x)]; exact Nat.mul_le_mul_right _ hx)

theorem terminal_rank {j : ℕ} (hj : j ≤ m x) :
    Fintype.card (Rows x j) ≤ b Q x :=
  (rows_upper (by have := h.large; omega) hj).trans
    ((Nat.pow_le_pow_right h.pos (by decide : 8 ≤ 399)).trans h.terminal_scale)

theorem terminal_weight {j : ℕ} (hj : j ≤ m x) :
    o Q x + (2 * j + 1) * R x ^ 8 ≤ 2 * b Q x := by
  have hx := h.large
  have hjx := hj.trans (m_le_x (by omega))
  have hc : 2 * j + 1 ≤ x ^ 2 := by nlinarith
  have hh : (2 * j + 1) * R x ^ 8 ≤ x ^ 50 := by
    rw [show 50 = 2 + 48 by rfl,pow_add]
    exact Nat.mul_le_mul hc (height_upper (by omega))
  have := hh.trans ((Nat.pow_le_pow_right h.pos (by decide : 50 ≤ 399)).trans h.terminal_scale)
  have := h.terminal_offset
  omega

end Colmez.Scales.ArchSize
