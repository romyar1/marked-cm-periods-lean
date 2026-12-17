import Colmez.FinalEstimate
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The rounded scales of §3

The index tends to infinity through the natural numbers. The functions
are total at small indices, where the formulas have no arithmetic use.
The exponential comparisons below take account of both roundings in
the weight parameter.
-/

noncomputable section
namespace Colmez.Scales

open Filter Topology Real

def W (x : ℕ) : ℝ := exp √(log x * log (log x))
def Y (x : ℕ) : ℕ := ⌊exp (W x)⌋₊
def m (x : ℕ) : ℕ := 2 ^ ⌈logb 2 √x⌉₊
def s (x : ℕ) : ℕ := 22 * ⌈logb 2 √x⌉₊
def T (x : ℕ) : ℕ := 2 ^ s x * 3 ^ (Nat.log 3 (s x) + 5)
def q (Q x : ℕ) : ℕ := Q * T x
def D (x : ℕ) : ℕ := 2 ^ ⌈logb 2 ((W x) ^ 4)⌉₊
def b (Q x : ℕ) : ℕ := q Q x * Y x * ⌈exp (W x ^ 6) / (q Q x * (Y x : ℝ))⌉₊
def L (Q x : ℕ) : ℝ := log (b Q x)
def a (Q x : ℕ) : ℕ := x * b Q x
def o (Q x : ℕ) : ℕ := a Q x / Y x

theorem W_one (x : ℕ) : 1 ≤ W x := Real.one_le_exp (Real.sqrt_nonneg _)
theorem W_pos (x : ℕ) : 0 < W x := zero_lt_one.trans_le (W_one x)
theorem Y_pos (x : ℕ) : 0 < Y x := Nat.floor_pos.mpr (Real.one_le_exp (W_pos x).le)
theorem T_pos (x : ℕ) : 0 < T x := by unfold T; positivity
theorem q_pos {Q : ℕ} (hQ : 0 < Q) (x : ℕ) : 0 < q Q x := Nat.mul_pos hQ (T_pos x)

theorem b_pos {Q : ℕ} (hQ : 0 < Q) (x : ℕ) : 0 < b Q x := by
  have hy := Y_pos x
  have hq := q_pos hQ x
  unfold b
  apply Nat.mul_pos (by positivity)
  exact Nat.ceil_pos.mpr (by positivity)

theorem o_mul_Y (Q x : ℕ) : o Q x * Y x = a Q x :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)

theorem m_pow (x : ℕ) : 2 ^ s x = m x ^ 22 := by
  rw [m, s, mul_comm, pow_mul]

private theorem dyadic_bounds {z : ℝ} (hz : 1 ≤ z) :
    z ≤ (2 : ℝ) ^ ⌈logb 2 z⌉₊ ∧ (2 : ℝ) ^ ⌈logb 2 z⌉₊ ≤ 2 * z := by
  have hz' := zero_lt_one.trans_le hz
  have h : 1 < (2 : ℝ) := by norm_num
  rw [← Real.rpow_natCast]
  refine ⟨(Real.logb_le_iff_le_rpow h hz').mp (Nat.le_ceil _), ?_⟩
  have hc := (Nat.ceil_lt_add_one (Real.logb_nonneg h hz)).le
  apply (Real.rpow_le_rpow_of_exponent_le h.le hc).trans
  rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hz',
    Real.rpow_one, mul_comm]

theorem m_bounds {x : ℕ} (hx : 1 ≤ (x : ℝ)) :
    √(x : ℝ) ≤ m x ∧ (m x : ℝ) ≤ 2 * √x := by
  have h : 1 ≤ √(x : ℝ) := by simpa using Real.sqrt_le_sqrt hx
  simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using dyadic_bounds h

theorem D_bounds (x : ℕ) : W x ^ 4 ≤ D x ∧ (D x : ℝ) ≤ 2 * W x ^ 4 := by
  simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using dyadic_bounds (one_le_pow₀ (W_one x) (n := 4))

theorem Y_bounds (x : ℕ) : (Y x : ℝ) ≤ exp (W x) ∧ exp (W x) ≤ 2 * Y x := by
  have h : (1 : ℝ) ≤ Y x := by exact_mod_cast Y_pos x
  have he : exp (W x) < (Y x : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨Nat.floor_le (exp_pos _).le, by linarith⟩

theorem b_bounds {Q : ℕ} (hQ : 0 < Q) (x : ℕ) :
    exp (W x ^ 6) ≤ b Q x ∧ (b Q x : ℝ) ≤ exp (W x ^ 6) + q Q x * (Y x : ℝ) := by
  have hy := Y_pos x
  have hq := q_pos hQ x
  have hp : 0 < q Q x * (Y x : ℝ) := by positivity
  unfold b
  push_cast
  refine ⟨(div_le_iff₀' hp).mp (Nat.le_ceil _), ?_⟩
  apply (mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (div_nonneg (exp_pos _).le hp.le)).le hp.le).trans
  rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one]

theorem tendsto_log_x : Tendsto (fun x : ℕ => log x) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_W : Tendsto W atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp
    (tendsto_log_x.atTop_mul_atTop₀ (tendsto_log_atTop.comp tendsto_log_x)))

theorem tendsto_Y : Tendsto Y atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp tendsto_W)

theorem tendsto_a {Q : ℕ} (hQ : 0 < Q) : Tendsto (a Q) atTop atTop :=
  tendsto_atTop_mono (fun x => Nat.le_mul_of_pos_right x (b_pos hQ x)) tendsto_id

private theorem log_pow_div (n : ℕ) :
    Tendsto (fun x : ℝ => (log x) ^ n / x) atTop (𝓝 0) := by
  simpa only [one_mul, add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero

/-- The logarithm of W is negligible relative to log x. -/
theorem log_W_div_log_x : Tendsto (fun x : ℕ => log (W x) / log x) atTop (𝓝 0) := by
  have h := ((log_pow_div 1).comp tendsto_log_x).sqrt
  rw [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [tendsto_log_x.eventually (eventually_gt_atTop 1)] with x hx
  have hx' := zero_lt_one.trans hx
  simp only [Function.comp_apply, pow_one, W, log_exp]
  conv_rhs => rhs; rw [← Real.sqrt_sq hx'.le]
  rw [← Real.sqrt_div (mul_nonneg hx'.le (log_nonneg hx.le))]
  congr 1
  field_simp

/-- Conversely, W dominates log x. -/
theorem log_x_div_W : Tendsto (fun x : ℕ => log x / W x) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x =>
    div_nonneg (log_natCast_nonneg x) (W_pos x).le) ?_ ((log_pow_div 2).comp tendsto_W)
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_x).eventually
    (eventually_ge_atTop 1)] with x hx
  change 1 ≤ log (log x) at hx
  have h := log_natCast_nonneg x
  apply div_le_div_of_nonneg_right _ (W_pos x).le
  rw [W, log_exp, Real.sq_sqrt (mul_nonneg h (zero_le_one.trans hx))]
  exact le_mul_of_one_le_right h hx

private theorem exp_compare {u v : ℕ → ℝ} (h : Tendsto (fun x => u x / v x) atTop (𝓝 0))
    (hv : Tendsto v atTop atTop) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => exp (u x) ^ n / exp (c * v x)) atTop (𝓝 0) := by
  have hl := (h.const_mul (n : ℝ)).sub (tendsto_const_nhds (x := c))
  have ht := hl.neg_mul_atTop (by simpa using hc) hv
  apply (tendsto_exp_atBot.comp ht).congr'
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with x hx
  simp only [Function.comp_apply]
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hx.ne', Real.exp_sub, Real.exp_nat_mul]

/-- Every fixed power of W is negligible relative to the rank scale. -/
theorem W_pow_div_sqrt (n : ℕ) :
    Tendsto (fun x : ℕ => W x ^ n / √(x : ℝ)) atTop (𝓝 0) := by
  have h := exp_compare log_W_div_log_x tendsto_log_x n (by norm_num : (0 : ℝ) < 1/2)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx' : 0 < (x : ℝ) := by positivity
  rw [Real.exp_log (W_pos x), one_div, inv_mul_eq_div, ← Real.log_sqrt hx'.le,
    Real.exp_log (Real.sqrt_pos.mpr hx')]

/-- The floor in Y costs at most a factor of two. -/
theorem pow_div_Y (n : ℕ) : Tendsto (fun x : ℕ => (x : ℝ) ^ n / Y x) atTop (𝓝 0) := by
  have h := (exp_compare log_x_div_W tendsto_W n one_pos).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hy : 0 < (Y x : ℝ) := by exact_mod_cast Y_pos x
  rw [one_mul, Real.exp_log (Nat.cast_pos.mpr hx), ← mul_div_assoc,
    div_le_div_iff₀ hy (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (Y_bounds x).2 (by positivity : 0 ≤ (x : ℝ) ^ n)).trans_eq
    (by ring)

/-- Every fixed power of the cutoff is negligible relative to the
rounded weight b, uniformly in the positive fixed modulus Q. -/
theorem Y_pow_div_b {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    Tendsto (fun x : ℕ => (Y x : ℝ) ^ n / b Q x) atTop (𝓝 0) := by
  have h : Tendsto (fun x => W x / W x ^ 6) atTop (𝓝 0) := by
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_W)
    apply h'.congr'
    exact Eventually.of_forall fun x => by
      have hx := W_pos x
      simp only [Function.comp_apply]
      field_simp
  have he := exp_compare h ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_W) n one_pos
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ he
  exact Eventually.of_forall fun x => by
    rw [one_mul]
    exact (div_le_div_of_nonneg_left (by positivity) (exp_pos _) (b_bounds hQ x).1).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Y_bounds x).1 n)
        (exp_pos _).le)

end Colmez.Scales
