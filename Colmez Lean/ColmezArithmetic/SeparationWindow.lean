import Colmez.ScalesRanks

/-!
# The three prime windows in §3

We first give the numerical estimates independently of the number
field. For a fixed field the uniform split-prime input will then be
supplied by the quadratic-logarithmic window theorem.
-/

noncomputable section
namespace Colmez.Scales
open Filter Topology Real

/-- The modulus used for all three primes. -/
def levelModulus (C Q x : ℕ) : ℕ := (C * Q) ^ (2 * (s x + 6))

theorem levelModulus_pos {C Q : ℕ} (hC : 0 < C) (hQ : 0 < Q) (x : ℕ) :
    0 < levelModulus C Q x := by unfold levelModulus; positivity

theorem q_dvd_levelModulus {Q : ℕ} (h₂ : 2 ∣ Q) (h₃ : 3 ∣ Q) (C x : ℕ) :
    q Q x ∣ levelModulus C Q x := by
  have hd := dvd_mul_left Q C
  have h := mul_dvd_mul hd (mul_dvd_mul (pow_dvd_pow_of_dvd (h₂.trans hd) (s x))
    (pow_dvd_pow_of_dvd (h₃.trans hd) (Nat.log 3 (s x) + 5)))
  rw [← pow_add, ← pow_succ'] at h
  exact h.trans (pow_dvd_pow _ (by have := Nat.log_le_self 3 (s x); omega))

theorem log_levelModulus_div_W (C Q : ℕ) :
    Tendsto (fun x => log (levelModulus C Q x) / W x) atTop (𝓝 0) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hs : Tendsto (fun x => (s x : ℝ) / W x) atTop (𝓝 0) := by
    have hh := log_x_div_W.const_mul (22 / log 2)
    rw [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun x =>
      div_nonneg (Nat.cast_nonneg _) (W_pos x).le) ?_ hh
    filter_upwards [eventually_ge_atTop 4] with x hx
    have hm := log_le_log (Nat.cast_pos.mpr (m_pos x)) (Nat.cast_le.mpr (m_le_x hx))
    have he := congrArg (fun n : ℕ => log n) (m_pow x)
    simp only [Nat.cast_pow, Nat.cast_ofNat, log_pow] at he
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (W_pos x).le
    rw [div_mul_eq_mul_div, le_div_iff₀ h₂]
    linarith
  have ht := (hs.add ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop tendsto_W)).const_mul
    (2 * log ((C * Q : ℕ) : ℝ))
  rw [add_zero, mul_zero] at ht
  apply ht.congr'
  filter_upwards with x
  rw [levelModulus, Nat.cast_pow, log_pow]
  push_cast
  ring

/-- The lower endpoint B of the terminal window, with M the product of
the two auxiliary primes and rd the stage root discriminant. -/
def levelEndpoint (Q x M : ℕ) (rd : ℝ) : ℝ :=
  m x * log (o Q x) + ((m x : ℝ) - 1) * log (M * rd / (2 * π)) - 15 / 2 * L Q x

/-- The uniform estimate needed for the split-prime theorem. Its input U
may depend both on the stage field and on the preceding choices of primes. -/
theorem level_width {Q : ℕ} (hQ : 0 < Q) (C : ℕ) {c : ℝ} (hc : 0 < c)
    (hC : 0 < C) :
    ∀ᶠ x : ℕ in atTop, ∀ U : ℝ, U ∈ Set.Icc (L Q x) ((x : ℝ) ^ 3) →
      1 ≤ U ∧ c * (log (levelModulus C Q x * U) + 1) ^ 2 ≤ √(L Q x) ∧ √(L Q x) ≤ U := by
  filter_upwards [(log_levelModulus_div_W C Q).eventually (gt_mem_nhds zero_lt_one),
    log_x_div_W.eventually (gt_mem_nhds zero_lt_one), tendsto_W.eventually
    (eventually_ge_atTop (25 * c)), eventually_ge_atTop 1] with x hu hx hw hx' U hU
  have hw1 := W_one x
  have hL := L_one hQ x
  have hU1 := hL.trans hU.1
  have hUp := zero_lt_one.trans_le hU1
  have hwp := W_pos x
  have hup := Nat.cast_pos (α := ℝ) |>.mpr (levelModulus_pos hC hQ x)
  have hu' := (div_lt_iff₀ hwp).mp hu
  have hx'' := (div_lt_iff₀ hwp).mp hx
  have ht := log_le_log hUp hU.2
  rw [log_pow] at ht
  norm_num at ht
  refine ⟨hU1, ?_, ?_⟩
  · rw [log_mul hup.ne' hUp.ne']
    have hb : log (levelModulus C Q x) + log U + 1 ≤ 5 * W x := by linarith
    have hn := add_nonneg (add_nonneg (log_natCast_nonneg (levelModulus C Q x))
      (log_nonneg hU1)) zero_le_one
    calc
      _ ≤ c * (5 * W x) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb 2) hc.le
      _ = (25 * c) * W x ^ 2 := by ring
      _ ≤ W x * W x ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ ≤ √(L Q x) := le_sqrt_of_sq_le ((by ring : (W x * W x ^ 2) ^ 2 = W x ^ 6).le.trans
        (L_lower hQ x))
  · apply le_trans _ hU.1
    exact sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- A fixed multiple of log x is eventually smaller than L. -/
theorem level_root_small {Q : ℕ} (hQ : 0 < Q) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop, A * log x ≤ L Q x := by
  have h := log_x_div_W.const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with x hx
  rw [← mul_div_assoc] at hx
  have hh := (div_lt_iff₀ (W_pos x)).mp hx
  rw [one_mul] at hh
  exact hh.le.trans ((le_self_pow₀ (W_one x) (by decide : 6 ≠ 0)).trans (L_lower hQ x))

theorem levelEndpoint_bounds {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ x : ℕ in atTop, ∀ (M : ℕ) (rd : ℝ), 0 < M → 0 < rd →
      log M ∈ Set.Icc (20 * L Q x) (22 * L Q x) → |log rd| ≤ L Q x →
      levelEndpoint Q x M rd ∈ Set.Icc (12 * L Q x) ((x : ℝ) ^ 3) := by
  filter_upwards [eventually_ge_atTop 26, five_L_le_x hQ, tendsto_L hQ |>.eventually
    (eventually_ge_atTop |log (2 * π)|), Y_le_o hQ, log_x_le_L hQ] with
    x hx hxl hπ hyo hl M rd hM hr hlog hd
  have hx' : (26 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hm' : (m x : ℝ) ≤ x := by exact_mod_cast m_le_x (show 4 ≤ x by omega)
  have hm : (3 : ℝ) ≤ m x := by
    refine le_trans (le_sqrt_of_sq_le ?_) (m_bounds hx1).1
    linarith
  have hL := L_one hQ x
  have ho : (1 : ℝ) ≤ o Q x := by exact_mod_cast (Y_pos x).trans_le hyo
  have hoa : o Q x ≤ a Q x := by
    rw [← o_mul_Y]
    exact Nat.le_mul_of_pos_right _ (Y_pos x)
  have hol := log_le_log (zero_lt_one.trans_le ho) (Nat.cast_le.mpr hoa)
  rw [a, Nat.cast_mul, log_mul (by positivity) (Nat.cast_ne_zero.mpr (b_pos hQ x).ne')] at hol
  change log (o Q x) ≤ log x + L Q x at hol
  have hlvl : log (M * rd / (2 * π)) ∈ Set.Icc (18 * L Q x) (24 * L Q x) := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hr.ne']
    constructor <;> linarith [hlog.1, hlog.2, (abs_le.mp hπ).1, (abs_le.mp hπ).2,
      (abs_le.mp hd).1, (abs_le.mp hd).2]
  unfold levelEndpoint
  have hmp : 0 ≤ (m x : ℝ) - 1 := by linarith
  have hLp : 0 ≤ L Q x := by linarith
  constructor
  · have hprod := mul_le_mul_of_nonneg_left hlvl.1 hmp
    have hprod' := mul_le_mul_of_nonneg_right hm hLp
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m x)) (log_nonneg ho)]
  · have hprod := mul_le_mul_of_nonneg_left hlvl.2 hmp
    have ho' := mul_le_mul_of_nonneg_left (show log (o Q x) ≤ 2 * L Q x by linarith)
      (Nat.cast_nonneg (α := ℝ) (m x))
    calc
      _ ≤ 26 * (m x : ℝ) * L Q x := by linarith
      _ ≤ (x : ℝ) * x * x := by gcongr; linarith
      _ = _ := by ring

end Colmez.Scales
