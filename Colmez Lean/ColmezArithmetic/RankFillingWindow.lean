import ColmezArithmetic.RankFillingSize
import ColmezArithmetic.RankLevelBounds

/-!
# The terminal prime and the error in the mass formula

The selected logarithmic interval gives N ≤ b^(60n). Its lower
bound follows already from the ordering of the three primes.
The bound 100 L ≤ m leaves enough room for b¹⁰ ≤ 2^ϱ.
-/

noncomputable section
open New NumberField Real SharedLean.CM
open scoped Classical
namespace Colmez.Scales

theorem FillingSize.ten_power {Q x : ℕ} (h : FillingSize Q x) (hQ : 0 < Q)
    {r : ℕ} (hr : 2 * r + 2 = m x) : (b Q x : ℝ) ^ 10 ≤ 2 ^ r := by
  have hb := b_pos hQ x
  have hl := h.log_room
  have he : 2 * (r : ℝ) + 2 = m x := by exact_mod_cast hr
  have ht := L_one hQ x
  change 100 * log (b Q x) ≤ _ at hl
  change 1 ≤ log (b Q x) at ht
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow]
  norm_num
  nlinarith [Real.log_two_gt_d9]

namespace SplitLevels
variable {F E : Type} [Field F] [NumberField F] [Field E] [CMType E]
    {C Q x : ℕ} (l : SplitLevels F E C Q x) (hQ : 0 < Q)

include hQ

theorem terminal_ten : (b Q x : ℝ) ^ 10 ≤ l.N :=
  (l.prime_size hQ 1).1.trans (Nat.cast_le.mpr l.second_lt_terminal.le)

theorem terminal_upper (ha : ArchSize Q x) (hd : rootDiscr E ≤ (b Q x : ℝ))
    {n : ℕ} (hn : 2 * n = m x) : (l.N : ℝ) ≤ (b Q x : ℝ) ^ (60 * n) := by
  have hx := ha.large
  have hb := b_pos hQ x
  have ho := (Y_pos x).trans_le ha.short
  have hL := L_one hQ x
  have hm : (1 : ℝ) ≤ m x := by exact_mod_cast m_pos x
  have he : 2 * (n : ℝ) = m x := by exact_mod_cast hn
  have hM := Nat.mul_pos l.first.prime.pos l.second.prime.pos
  have hN := l.terminal.prime.pos
  have hr := New.rootDiscr_pos E
  have hπ : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have ho' : log (o Q x) ≤ 2 * L Q x := by
    have h := log_le_log (Nat.cast_pos.mpr ho) (Nat.cast_le.mpr ArchSize.short_le_weight)
    rw [a, Nat.cast_mul, log_mul (by positivity) (by positivity)] at h
    change log (o Q x) ≤ log x + L Q x at h
    linarith [ha.small]
  have hu : log (((l.p₀ * l.p₁ : ℕ) : ℝ) * rootDiscr E / (2 * π)) ≤ 23 * L Q x := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hr.ne']
    have hd' : log (rootDiscr E) ≤ L Q x := log_le_log hr hd
    linarith [l.product_log.2, log_nonneg hπ]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, Nat.cast_mul, Nat.cast_ofNat]
  change _ ≤ 60 * (n : ℝ) * L Q x
  refine l.terminal_log.2.trans ?_
  rw [levelEndpoint]
  have h₁ := mul_le_mul_of_nonneg_left ho' (Nat.cast_nonneg (α := ℝ) (m x))
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hm)
  have h₃ := Real.sqrt_le_self_iff.mpr (.inr hL)
  have h₄ := congrArg (fun t : ℝ ↦ t * L Q x) he
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m x)) (by linarith : 0 ≤ L Q x)]

end SplitLevels
end Colmez.Scales

namespace Colmez.RankFilling

theorem mass_error {r f b N : ℝ} (hb : 1 ≤ b)
    (hr' : 8 * r ≤ b) (hf' : 1000 * f ≤ b) (hN : b ^ 10 ≤ N)
    {u : ℝ} (hu : b ^ 10 ≤ u) :
    r * (2 / u) + 2 * (f * (2 / N)) ≤ 2 * b⁻¹ ^ 9 / (b⁻¹ ^ 9 + 2) := by
  have h₀ : 0 < b := by linarith
  have hN₀ : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu₀ : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hb₉ : b⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb)
  have he : b * (2 / b ^ 10) = 2 * b⁻¹ ^ 9 := by
    rw [inv_pow]
    field_simp
  have h₁ : r * (2 / u) ≤ b⁻¹ ^ 9 / 4 := by
    calc
      _ ≤ b / 8 * (2 / b ^ 10) := by gcongr; linarith
      _ = _ := by linarith
  have h₂ : 2 * (f * (2 / N)) ≤ b⁻¹ ^ 9 / 4 := by
    calc
      _ ≤ 2 * (b / 16 * (2 / b ^ 10)) := by gcongr; linarith
      _ = _ := by linarith
  refine le_trans (add_le_add h₁ h₂) ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hb₉ (show 0 ≤ b⁻¹ ^ 9 by positivity)]

end Colmez.RankFilling
