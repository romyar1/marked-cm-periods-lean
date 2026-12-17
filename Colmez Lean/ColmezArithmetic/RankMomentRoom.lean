import ColmezArithmetic.RankFillingSize

/-!
# Numerical room in the logarithmic moment estimate

A fixed power of x fits inside b. This bounds log x in terms of
L, and the interval of m strings occupies a negligible fraction
of the rank k. The explicit constants suffice for the moment window.
-/

noncomputable section
open New NumberField Real
open scoped Classical
set_option exponentiation.threshold 500
namespace Colmez.Scales.FillingSize
variable {Q x : ℕ} (h : FillingSize Q x) (hQ : 0 < Q)

include h

theorem rank_room : 1000 * m x ^ 2 ≤ k x :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (m_pos x) (by decide : 2 ≤ 9))).trans
    (power_nine h.huge)

theorem tail_room : m x * (k x + 2 * m x * R x ^ 8) ≤ o Q x := by
  have hx := h.huge
  have hk := (k_bounds (by omega : 4 ≤ x)).2
  have hm := m_le_x (by omega : 4 ≤ x)
  have hh := height_upper (by omega : 8 ≤ x)
  have hk' := hk.trans (Nat.pow_le_pow_right h.toArchSize.pos (by decide : 6 ≤ 49))
  calc
    _ ≤ x * (x^49 + 2 * x * x^48) := by gcongr
    _ = 3 * x^50 := by ring
    _ ≤ x * x^50 := Nat.mul_le_mul_right _ (by omega)
    _ = x ^ 51 := (pow_succ' _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right h.toArchSize.pos (by decide : 51 ≤ 400)).trans
      (h.lower.trans h.short)

theorem height_large : k x ≤ R x ^ 8 := by
  have hk := lower_rank (by have := h.huge; omega : 8 ≤ x)
  have hm := m_pos x
  exact (show k x ≤ R x by omega).trans (Nat.le_self_pow (by decide) _)

theorem log_x_small : 399 * log x ≤ L Q x := by
  have hp := h.toArchSize.pos
  have he : (x : ℝ)^399 ≤ b Q x := by exact_mod_cast h.toArchSize.bessel_base
  have hl := log_le_log (by positivity) he
  rw [log_pow, Nat.cast_ofNat] at hl
  exact hl

theorem log_large : 256 ≤ L Q x := by
  have hx : (2 : ℝ) ^ 2 ≤ x := by exact_mod_cast (show 2 ^ 2 ≤ x by have := h.huge; omega)
  have hl := log_le_log (by norm_num) hx
  rw [log_pow, Nat.cast_ofNat] at hl
  linarith [log_two_gt_d9,h.log_x_small]

theorem log_pi : |log (2*π)| ≤ L Q x := by
  rw [abs_of_nonneg (log_nonneg (by linarith [pi_gt_three]))]
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 2*π),pi_lt_four,h.log_large]

theorem width : √(L Q x) ≤ L Q x / 16 := by
  have hl := h.log_large
  exact sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

include hQ in
theorem log_short : log (o Q x) ∈ Set.Icc 0 (2 * L Q x) := by
  have ho := (Y_pos x).trans_le h.short
  have hx := h.toArchSize.pos
  have hb := b_pos hQ x
  have hl := log_le_log (Nat.cast_pos.mpr ho) (Nat.cast_le.mpr ArchSize.short_le_weight)
  rw [a,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl
  change log (o Q x) ≤ log x + L Q x at hl
  exact ⟨log_natCast_nonneg _,by linarith [h.small]⟩

end Colmez.Scales.FillingSize
