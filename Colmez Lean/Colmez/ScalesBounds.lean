import Colmez.Scales

/-!
# Estimates for the modulus, the logarithmic weight and the loss terms

The estimates retain the two powers of the logarithmic cutoff lost at
the discarded primes. The critical rank and terminal losses only require
a fixed power of W divided by the square root of x.
-/

noncomputable section
namespace Colmez.Scales

open Filter Topology Real

theorem m_pos (x : ℕ) : 0 < m x := by unfold m; positivity
theorem D_pos (x : ℕ) : 0 < D x := by unfold D; positivity

theorem q_bound (Q x : ℕ) : q Q x ≤ Q * (m x ^ 22 * (m x ^ 22 * 3 ^ 5)) := by
  have hs : 3 ^ Nat.log 3 (s x) ≤ 2 ^ s x := by
    by_cases h : s x = 0
    · simp [h]
    exact (Nat.pow_log_le_self 3 h).trans Nat.lt_two_pow_self.le
  rw [q, T, pow_add, ← m_pow]
  gcongr

theorem log_q_bound {Q x : ℕ} (hQ : 0 < Q) (hx : 1 ≤ (x : ℝ)) :
    log (q Q x) ≤ (log Q + 44 * log 2 + log 243) + 22 * log x := by
  have hm := m_pos x
  have hq := q_pos hQ x
  have hx' := zero_lt_one.trans_le hx
  have he := log_le_log (by positivity : 0 < (m x : ℝ)) (m_bounds hx).2
  rw [log_mul (by norm_num) (by positivity), log_sqrt hx'.le] at he
  apply (log_le_log (by positivity : 0 < (q Q x : ℝ))
    (Nat.cast_le.mpr (q_bound Q x))).trans
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  linarith

theorem log_q_div_W {Q : ℕ} (hQ : 0 < Q) :
    Tendsto (fun x => log (q Q x) / W x) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x := log Q + 44 * log 2 + log 243)).div_atTop
    tendsto_W).add (log_x_div_W.const_mul 22)
  rw [mul_zero, add_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun x =>
    div_nonneg (log_natCast_nonneg _) (W_pos x).le) ?_ he
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (log_q_bound hQ (by exact_mod_cast hx)) (W_pos x).le

theorem L_lower {Q : ℕ} (hQ : 0 < Q) (x : ℕ) : W x ^ 6 ≤ L Q x := by
  simpa only [log_exp, L] using log_le_log (exp_pos _) (b_bounds hQ x).1

theorem L_one {Q : ℕ} (hQ : 0 < Q) (x : ℕ) : 1 ≤ L Q x :=
  (one_le_pow₀ (W_one x)).trans (L_lower hQ x)

theorem tendsto_L {Q : ℕ} (hQ : 0 < Q) : Tendsto (L Q) atTop atTop :=
  tendsto_atTop_mono (L_lower hQ) ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_W)

theorem L_upper {Q : ℕ} (hQ : 0 < Q) : ∀ᶠ x in atTop, L Q x ≤ 2 * W x ^ 6 := by
  filter_upwards [(log_q_div_W hQ).eventually (gt_mem_nhds zero_lt_one),
    tendsto_W.eventually (eventually_ge_atTop 2)] with x hq hw
  have hw' := W_one x
  have hq' : (q Q x : ℝ) ≤ exp (W x) := by
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr (q_pos hQ x))]
    simpa using ((div_lt_iff₀ (W_pos x)).mp hq).le
  have he : q Q x * (Y x : ℝ) ≤ exp (W x ^ 6) := by
    apply (mul_le_mul hq' (Y_bounds x).1 (by positivity) (exp_pos _).le).trans
    rw [← exp_add, Real.exp_le_exp]
    have h26 : W x ^ 2 ≤ W x ^ 6 := pow_le_pow_right₀ hw' (by decide)
    nlinarith
  have hb := (b_bounds hQ x).2.trans (add_le_add le_rfl he)
  rw [← two_mul] at hb
  have h := log_le_log (Nat.cast_pos.mpr (b_pos hQ x)) hb
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold L
  linarith [one_le_pow₀ hw' (n := 6)]

theorem log_x_le_L {Q : ℕ} (hQ : 0 < Q) : ∀ᶠ x : ℕ in atTop, log x ≤ L Q x := by
  filter_upwards [log_x_div_W.eventually (gt_mem_nhds zero_lt_one)] with x hx
  have h : log x ≤ W x := by simpa using ((div_lt_iff₀ (W_pos x)).mp hx).le
  exact h.trans ((le_self_pow₀ (W_one x) (by decide : 6 ≠ 0)).trans (L_lower hQ x))

theorem log_Y_bound (x : ℕ) : log (Y x) ≤ W x := by
  simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr (Y_pos x)) (Y_bounds x).1

theorem Y_le_o {Q : ℕ} (hQ : 0 < Q) : ∀ᶠ x in atTop, Y x ≤ o Q x := by
  filter_upwards [(Y_pow_div_b hQ 2).eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with x hy hx
  have hy' : (Y x : ℝ) ^ 2 ≤ (b Q x : ℝ) := by
    simpa using ((div_lt_iff₀ (Nat.cast_pos.mpr (b_pos hQ x))).mp hy).le
  have h : Y x ^ 2 ≤ b Q x := by exact_mod_cast hy'
  apply le_of_mul_le_mul_right _ (Y_pos x)
  rw [o_mul_Y, ← sq, a]
  exact h.trans (Nat.le_mul_of_pos_left _ hx)

/-- This bound controls the source and terminal charges, as well as the
smaller correction to the lower endpoint of the level interval. -/
theorem D_L_div_sqrt {Q : ℕ} (hQ : 0 < Q) :
    Tendsto (fun x => D x * L Q x / √(x : ℝ)) atTop (𝓝 0) := by
  have h := (W_pow_div_sqrt 10).const_mul 4
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun x => by
    have := L_one hQ x
    positivity) ?_ h
  filter_upwards [L_upper hQ] with x hx
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (mul_le_mul (D_bounds x).2 hx (zero_le_one.trans (L_one hQ x))
    (by positivity)).trans_eq (by ring)

theorem L_div_m {Q : ℕ} (hQ : 0 < Q) :
    Tendsto (fun x => L Q x / m x) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x =>
    div_nonneg (zero_le_one.trans (L_one hQ x)) (by positivity)) ?_ (D_L_div_sqrt hQ)
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hL := zero_le_one.trans (L_one hQ x)
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hD : (1 : ℝ) ≤ D x := by exact_mod_cast D_pos x
  exact (div_le_div_of_nonneg_left hL (by positivity) (m_bounds hx').1).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hL hD) (sqrt_nonneg _))

theorem D_L_m_div_x {Q : ℕ} (hQ : 0 < Q) :
    Tendsto (fun x : ℕ => D x * L Q x * m x / x) atTop (𝓝 0) := by
  have h := (D_L_div_sqrt hQ).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun x => by
    have := L_one hQ x
    positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hr : 0 < √(x : ℝ) := by positivity
  have hL := L_one hQ x
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (m_bounds hx').2
    (by positivity : 0 ≤ D x * L Q x)) (Nat.cast_nonneg x)).trans_eq
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) hr.ne']
  linear_combination 2 * (D x : ℝ) * L Q x * Real.sq_sqrt (Nat.cast_nonneg x)

theorem D_pow_div_Y (n : ℕ) :
    Tendsto (fun x : ℕ => (D x : ℝ) * x ^ n / Y x) atTop (𝓝 0) := by
  have h := (pow_div_Y (n + 1)).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [(W_pow_div_sqrt 4).eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with x hw hx
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hs : W x ^ 4 ≤ √(x : ℝ) := by
    simpa using ((div_lt_iff₀ (by positivity : 0 < √(x : ℝ))).mp hw).le
  have hsx : √(x : ℝ) ≤ x := by nlinarith [Real.sq_sqrt (show 0 ≤ (x : ℝ) by positivity)]
  have hD := (D_bounds x).2.trans
    (mul_le_mul_of_nonneg_left (hs.trans hsx) (by norm_num))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hD (by positivity :
    0 ≤ (x : ℝ) ^ n)).trans_eq (by ring)) (by positivity)

theorem progression_loss :
    Tendsto (fun x => (1 + log (Y x)) ^ 2 / D x) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (4 : ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_W)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  exact Eventually.of_forall fun x => by
    have hW := W_pos x
    have hl : 1 + log (Y x) ≤ 2 * W x := by linarith [W_one x, log_Y_bound x]
    have hn := log_natCast_nonneg (Y x)
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) (D_bounds x).1).trans
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2)
      (by positivity : 0 ≤ W x ^ 4)).trans_eq
    simp only [Function.comp_apply]
    field_simp
    ring

end Colmez.Scales
