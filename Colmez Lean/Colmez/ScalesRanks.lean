import Colmez.ScalesSequence

/-!
# Ranks, thin marks, and the number of boxes

We use the rank parameter t of §3. The number of edges is m. The
quantity `rankMax` is the n used for the upper chain in §8.
-/

noncomputable section
namespace Colmez.Scales

open Filter Topology Real

def R (x : ℕ) : ℕ := 3 ^ ⌈logb 3 ((x : ℝ) ^ 5)⌉₊
def k (x : ℕ) : ℕ := R x + 1 - m x
def t (x : ℕ) : ℕ := 5 * R x
def Δ (x : ℕ) : ℕ := 2 * R x ^ 8
def rankMax (x : ℕ) : ℕ := k x + m x * (t x + 1)
def A (x : ℕ) : ℕ := T x / D x
def boxes (Q f x : ℕ) : ℕ := 2 + f * (a Q x + k x * o Q x + x ^ 60)

theorem D_dvd_m : ∀ᶠ x in atTop, D x ∣ m x := by
  filter_upwards [(W_pow_div_sqrt 4).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_ge_atTop 1] with x hw hx
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h := (div_lt_iff₀ (by positivity : 0 < √(x : ℝ))).mp hw
  have hD : (D x : ℝ) ≤ m x :=
    (D_bounds x).2.trans ((show 2 * W x ^ 4 ≤ √(x : ℝ) by linarith).trans (m_bounds hx').1)
  have hDm : D x ≤ m x := by exact_mod_cast hD
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hDm)

theorem D_dvd_T : ∀ᶠ x in atTop, D x ∣ T x := by
  filter_upwards [D_dvd_m] with x h
  rw [T, m_pow]
  exact dvd_mul_of_dvd_left (h.trans (dvd_pow_self _ (by decide : 22 ≠ 0))) _

theorem marks_count : ∀ᶠ x in atTop, D x * A x = T x :=
  D_dvd_T.mono fun _ h => Nat.mul_div_cancel' h

theorem thin_ratio :
    ∀ᶠ x in atTop, ∀ C f : ℝ, f ≤ C * T x → f ≤ C * D x * A x := by
  filter_upwards [marks_count] with x hx
  intro C f hf
  rwa [mul_assoc, ← Nat.cast_mul, hx]

theorem R_bounds {x : ℕ} (hx : 1 ≤ x) : x ^ 5 ≤ R x ∧ R x ≤ 3 * x ^ 5 := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hz := one_le_pow₀ hx' (n := 5)
  have hz' := zero_lt_one.trans_le hz
  have h : 1 < (3 : ℝ) := by norm_num
  suffices (x : ℝ) ^ 5 ≤ R x ∧ (R x : ℝ) ≤ 3 * x ^ 5 by exact_mod_cast this
  rw [R, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (3 : ℝ)]
  refine ⟨(Real.logb_le_iff_le_rpow h hz').mp (Nat.le_ceil _), ?_⟩
  have hc := (Nat.ceil_lt_add_one (Real.logb_nonneg h hz)).le
  apply (Real.rpow_le_rpow_of_exponent_le h.le hc).trans
  rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hz',
    Real.rpow_one, mul_comm]

theorem m_le_x {x : ℕ} (hx : 4 ≤ x) : m x ≤ x := by
  have hx' : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hm := (m_bounds (show (1 : ℝ) ≤ x by linarith)).2
  have hs := Real.sq_sqrt (show 0 ≤ (x : ℝ) by positivity)
  have h : (m x : ℝ) ≤ x := by nlinarith
  exact_mod_cast h

theorem k_bounds {x : ℕ} (hx : 4 ≤ x) : x ≤ k x ∧ k x ≤ x ^ 6 := by
  have hx' : 1 ≤ x := by omega
  have h₁ := R_bounds hx'
  have h₂ := m_le_x hx
  have h₃ : x ^ 2 ≤ x ^ 5 := Nat.pow_le_pow_right hx' (by decide)
  have h₄ : 4 * x ^ 5 ≤ x ^ 6 := by
    rw [show 6 = 5 + 1 by decide, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hx
  have h₅ := one_le_pow₀ hx' (n := 5)
  have h₆ : 2 * x ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  unfold k
  omega

theorem rank_bound {x : ℕ} (hx : 8 ≤ x) : rankMax x ≤ x ^ 8 := by
  have hx' : 1 ≤ x := by omega
  have ht : t x + 1 ≤ 16 * x ^ 5 := by
    unfold t
    have h := (R_bounds hx').2
    have h' := one_le_pow₀ hx' (n := 5)
    omega
  calc
    rankMax x ≤ x ^ 6 + x * (16 * x ^ 5) :=
      Nat.add_le_add (k_bounds (by omega : 4 ≤ x)).2 (Nat.mul_le_mul (m_le_x (by omega)) ht)
    _ = 17 * x ^ 6 := by ring
    _ ≤ x ^ 2 * x ^ 6 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = x ^ 8 := by ring

set_option maxRecDepth 4096 in
theorem box_bound {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ x in atTop, ∀ f : ℕ, 1 ≤ f → boxes Q f x ≤ 5 * f * a Q x := by
  filter_upwards [(pow_div_Y 60).eventually (gt_mem_nhds zero_lt_one),
    Y_le_o hQ, eventually_ge_atTop 4] with x hy ho hx
  intro f hf
  have hx' : 1 ≤ x := by omega
  have hy' : (x : ℝ) ^ 60 ≤ Y x := by
    simpa only [one_mul] using ((div_lt_iff₀ (show (0 : ℝ) < Y x from Nat.cast_pos.mpr (Y_pos x))).mp hy).le
  have hJ : x ^ 60 ≤ Y x := by exact_mod_cast hy'
  have hk := ((k_bounds hx).2.trans (Nat.pow_le_pow_right hx' (by decide : 6 ≤ 60))).trans hJ
  have hko : k x * o Q x ≤ a Q x := by
    rw [← o_mul_Y, mul_comm]
    exact Nat.mul_le_mul_left _ hk
  have hoa : o Q x ≤ a Q x := by rw [← o_mul_Y]; exact Nat.le_mul_of_pos_right _ (Y_pos x)
  have ha := (Y_pos x).trans_le (ho.trans hoa)
  have hJa := hJ.trans (ho.trans hoa)
  have hfa := Nat.mul_pos hf ha
  unfold boxes
  have h₁ := Nat.mul_le_mul_left f hko
  have h₂ := Nat.mul_le_mul_left f hJa
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc 5]
  omega

theorem five_L_le_x {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ x in atTop, 5 * L Q x ≤ x := by
  filter_upwards [(L_div_m hQ).eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 5)), eventually_ge_atTop 4] with x hl hx
  have h := (div_lt_iff₀ (Nat.cast_pos.mpr (m_pos x))).mp hl
  have hm : (m x : ℝ) ≤ x := by exact_mod_cast m_le_x hx
  linarith

/-- The half degree is allowed to be any positive integer bounded by a
fixed multiple of T. -/
theorem log_boxes_bound {Q : ℕ} (hQ : 0 < Q) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x in atTop, ∀ f : ℕ, 1 ≤ f → (f : ℝ) ≤ C * T x → log (boxes Q f x) ≤ x := by
  filter_upwards [box_bound hQ, five_L_le_x hQ, log_x_le_L hQ,
    (tendsto_L hQ).eventually (eventually_ge_atTop (log 5)),
    (tendsto_L hQ).eventually (eventually_ge_atTop (log C)),
    (log_q_div_W hQ).eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with x hb hl hx h5 hc hq hx'
  intro f hf hft
  have ht : (T x : ℝ) ≤ q Q x := by exact_mod_cast Nat.le_mul_of_pos_left (T x) hQ
  have ht' : log (q Q x) ≤ W x := by simpa using ((div_lt_iff₀ (W_pos x)).mp hq).le
  have hw : W x ≤ L Q x :=
    (le_self_pow₀ (W_one x) (by decide : 6 ≠ 0)).trans (L_lower hQ x)
  have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hfl := log_le_log hf' (hft.trans (mul_le_mul_of_nonneg_left ht hC.le))
  rw [log_mul hC.ne' (Nat.cast_pos.mpr (q_pos hQ x)).ne'] at hfl
  have ha : (0 : ℝ) < a Q x := Nat.cast_pos.mpr (Nat.mul_pos hx' (b_pos hQ x))
  have hbox : 0 < boxes Q f x := by unfold boxes; omega
  apply (log_le_log (Nat.cast_pos.mpr hbox) (Nat.cast_le.mpr (hb f hf))).trans
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    log_mul (by positivity) ha.ne', log_mul (by norm_num) hf'.ne', a, Nat.cast_mul,
    log_mul (Nat.cast_pos.mpr hx').ne' (Nat.cast_pos.mpr (b_pos hQ x)).ne']
  change log 5 + log f + (log x + L Q x) ≤ _
  linarith

end Colmez.Scales
