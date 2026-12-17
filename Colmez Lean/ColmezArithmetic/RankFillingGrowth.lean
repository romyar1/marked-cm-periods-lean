import ColmezArithmetic.RankBesselShape
import ColmezArithmetic.RankBesselScales

/-!
# Uniform size margin for the arithmetic filling

All extra inequalities hold eventually in the marked tower. The
fixed bottom constants enter only into the threshold on x.
-/
noncomputable section
open New NumberField Filter Real
open scoped Classical Topology
namespace Colmez.Scales

structure FillingSize (Q x : ℕ) : Prop extends ArchSize Q x where
  huge : 10 ^ 20 ≤ x
  growth : x ^ (35 * 1000) ≤ b Q x
  log_room : 100 * L Q x ≤ m x

theorem eventually_weight_power {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    ∀ᶠ x in atTop, x ^ n ≤ b Q x := by
  filter_upwards [archSize hQ, (pow_div_Y (n+1)).eventually (gt_mem_nhds zero_lt_one)] with x h hY
  have ht := (div_lt_iff₀ (Nat.cast_pos.mpr (Y_pos x) : (0 : ℝ) < Y x)).mp hY
  rw [one_mul] at ht
  have he : x ^ (n + 1) ≤ Y x := by exact_mod_cast ht.le
  rw [pow_succ'] at he
  exact Nat.le_of_mul_le_mul_left (he.trans (h.short.trans ArchSize.short_le_weight)) h.pos

theorem fillingSize {Q : ℕ} (hQ : 0 < Q) : ∀ᶠ x in atTop, FillingSize Q x := by
  filter_upwards [archSize hQ, eventually_ge_atTop (10 ^ 20),
    eventually_weight_power hQ (35 * 1000),
    (L_div_m hQ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))]
    with x h hx hY hL
  refine ⟨h,hx,hY,?_⟩
  have ht := (div_lt_iff₀ (Nat.cast_pos.mpr (m_pos x) : (0 : ℝ) < m x)).mp hL
  linarith

variable {Q x : ℕ}

theorem power_nine (hx : 10 ^ 20 ≤ x) : 1000 * m x ^ 9 ≤ k x := by
  have hm := (m_square (by omega : 1 ≤ x)).2
  have hM : 512000 * m x ≤ x := by
    by_contra! he
    have h₁ := Nat.pow_le_pow_left he.le 2
    rw [mul_pow, sq x] at h₁
    have h₂ := h₁.trans (Nat.mul_le_mul_left _ hm)
    rw [← mul_assoc] at h₂
    have := Nat.le_of_mul_le_mul_right h₂ (by omega : 0 < x)
    omega
  have h₁ : 2 * (1000 * m x ^ 9) ≤ x ^ 5 := by
    calc
      _ = 2000 * (m x ^ 2)^4 * m x := by ring
      _ ≤ 2000 * (4*x)^4 * m x := by gcongr
      _ = x^4 * (512000 * m x) := by ring
      _ ≤ x^4 * x := Nat.mul_le_mul_left _ hM
      _ = _ := (pow_succ _ _).symm
  have h₂ := (R_bounds (by omega : 1 ≤ x)).1
  have h₃ := Nat.le_self_pow (by decide : 9 ≠ 0) (m x)
  unfold k
  omega

theorem k_le_T (hx : 10 ^ 20 ≤ x) : k x ≤ T x := by
  have hm := (m_square (by omega : 1 ≤ x)).1
  calc
    _ ≤ x ^ 6 := (k_bounds (by omega : 4 ≤ x)).2
    _ ≤ (m x ^ 2) ^ 6 := Nat.pow_le_pow_left hm _
    _ ≤ m x ^ 22 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (m_pos x) (by decide)
    _ ≤ T x := by rw [T, m_pow]; exact Nat.le_mul_of_pos_right _ (by positivity)

namespace FillingSize
variable (h : FillingSize Q x)
include h

theorem power_base (hQ : 0 < Q) {r : ℕ} (hr : 2 * r + 2 = m x) :
    (b Q x : ℝ) ^ 6 ≤ 2 ^ r := by
  have hb : 0 < (b Q x : ℝ) := Nat.cast_pos.mpr (b_pos hQ x)
  have hl := h.log_room
  have he : 2 * (r : ℝ) + 2 = m x := by exact_mod_cast hr
  have ht := L_one hQ x
  change 100 * log (b Q x) ≤ _ at hl
  change 1 ≤ log (b Q x) at ht
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow]
  norm_num
  nlinarith [Real.log_two_gt_d9]

theorem half_power (hQ : 0 < Q) {r : ℕ} (hr : 2 * r + 2 = m x) :
    (2 : ℝ)⁻¹ ^ r ≤ (b Q x : ℝ)⁻¹ ^ 6 := by
  rw [inv_pow, inv_pow]
  have hb := b_pos hQ x
  exact inv_anti₀ (by positivity) (h.power_base hQ hr)

theorem f_thousand {f : ℕ} (hf : f ≤ x ^ 14) : 1000 * f ≤ b Q x := by
  have := h.huge
  exact (Nat.mul_le_mul (by omega : 1000 ≤ x) hf).trans
    ((pow_succ' x 14).symm.le.trans (h.toArchSize.bessel_small (by decide)))

end FillingSize
end Colmez.Scales
