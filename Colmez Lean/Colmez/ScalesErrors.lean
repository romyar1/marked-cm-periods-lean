import Colmez.ScalesColumns

/-!
# Summing the raw estimates at the finite primes

This file relates the finite allowance used in `EvaluatedWindow` to the
error on a single good prime from §8 and the fixed-prime scale and digit
losses of §9. The formula for the box count uses the rounded parameters.
-/

noncomputable section
namespace Colmez.Scales

open Filter Real Finset

/-- Sum of all three good-prime errors after allowing for both lists
and all m edges. -/
def goodErrors (Q x f : ℕ) (w : ImageWindow) (P : Finset ℕ) : ℝ :=
  2 * ∑ p ∈ P, w.m * goodPrimeError (D x) w.Y (boxes Q f x) w.A w.a
    ((x : ℝ) ^ 60) ((f : ℝ) * rankMax x ^ 3) p * log p

/-- The factor c(p) is fixed once the bottom field has been chosen. -/
def fixedErrors (Q n x f : ℕ) (w : ImageWindow) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  2 * w.m * ∑ p ∈ P,
    (c p * f * (k x * w.o + x ^ n) +
      (f : ℝ) * rankMax x ^ 3 * (1 + logb p (boxes Q f x))) * log p

def fixedConstant (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  2 * ∑ p ∈ P, (c p * log p + (log p + 1))

private theorem log_four : log 4 ≤ 3 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private theorem cube_rank {x : ℕ} (hx : 8 ≤ x) :
    (rankMax x : ℝ) ^ 3 ≤ (x : ℝ) ^ 60 := by
  have h : (rankMax x : ℝ) ≤ (x : ℝ) ^ 8 := by exact_mod_cast rank_bound hx
  apply (pow_le_pow_left₀ (by positivity) h 3).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ x)) (by decide)

theorem goodErrors_bound {Q x f n : ℕ} {w : ImageWindow}
    (hx : 8 ≤ x) (hn : 61 ≤ n) (hD : 4 ≤ D x) (hY : 0 < w.Y)
    (hH : log (boxes Q f x) ≤ x) (hm : 0 ≤ w.m) (hA : 0 ≤ w.A) (hf : w.A ≤ f)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    goodErrors Q x f w P ≤ 6 * (w.scale * ((1 + log w.Y) ^ 2 / D x) +
      w.m * f * x ^ n * w.Y) := by
  have hx' : (8 : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ : log 4 + 4 ≤ (x : ℝ) := by linarith [log_four]
  have h₂ : log 4 + log (boxes Q f x) ≤ 2 * (x : ℝ) := by linarith [log_four]
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hm' := log_natCast_nonneg (boxes Q f x)
  have hp : (x : ℝ) ^ 61 ≤ (x : ℝ) ^ n :=
    pow_le_pow_right₀ (by linarith) hn
  have hJ : w.A * x ^ 60 * ((log 4 + 4) * w.Y) ≤ (f : ℝ) * x ^ n * w.Y := by
    calc
      _ ≤ (f : ℝ) * x ^ 60 * ((x : ℝ) * w.Y) := by gcongr
      _ = (f : ℝ) * x ^ 61 * w.Y := by ring
      _ ≤ _ := by gcongr
  have hB : (f : ℝ) * rankMax x ^ 3 * ((log 4 + log (boxes Q f x)) * w.Y) ≤
      2 * ((f : ℝ) * x ^ n * w.Y) := by
    calc
      _ ≤ (f : ℝ) * x ^ 60 * (2 * (x : ℝ) * w.Y) := by
        have h := cube_rank hx
        gcongr
      _ = 2 * ((f : ℝ) * x ^ 61 * w.Y) := by ring
      _ ≤ _ := by gcongr
  have hbox : 1 ≤ boxes Q f x := by unfold boxes; omega
  apply (good_window_error w hD hY hbox hm hA (by positivity : 0 ≤ (x : ℝ) ^ 60)
    (by positivity : 0 ≤ (f : ℝ) * rankMax x ^ 3) P hP).trans
  have hS : 0 ≤ w.scale * ((1 + log w.Y) ^ 2 / D x) := by
    unfold ImageWindow.scale
    positivity
  unfold ImageWindow.scale at hS ⊢
  simp only [div_eq_mul_inv] at hS ⊢
  linarith only [hS, mul_le_mul_of_nonneg_left hJ hm, mul_le_mul_of_nonneg_left hB hm]

private theorem fixed_prime_bound {Q x f n p : ℕ} {o c : ℝ}
    (hx : 8 ≤ x) (hn : 61 ≤ n) (hH : log (boxes Q f x) ≤ x)
    (hp : p.Prime) (ho : 0 ≤ o) (hc : 0 ≤ c) :
    (c * f * (k x * o + x ^ n) + (f : ℝ) * rankMax x ^ 3 *
      (1 + logb p (boxes Q f x))) * log p ≤
      (f : ℝ) * x ^ n * (o + 1) * (c * log p + (log p + 1)) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hl := log_pos hp'
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hk : (k x : ℝ) ≤ (x : ℝ) ^ n := by
    apply le_trans _ (pow_le_pow_right₀ hx' (show 6 ≤ n by omega))
    exact_mod_cast (k_bounds (show 4 ≤ x by omega)).2
  have hd : (1 + logb p (boxes Q f x)) * log p ≤ x * (log p + 1) := by
    rw [add_mul, one_mul, logb, div_mul_cancel₀ _ hl.ne']
    nlinarith
  have he : k x * o + x ^ n ≤ (x : ℝ) ^ n * (o + 1) := by
    rw [mul_add, mul_one]
    gcongr
  rw [add_mul, mul_add ((f : ℝ) * x ^ n * (o + 1))]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ c * f)) hl.le).trans_eq
    ring
  · rw [mul_assoc]
    calc
      _ ≤ (f : ℝ) * rankMax x ^ 3 * (x * (log p + 1)) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ (f : ℝ) * x ^ 60 * (x * (log p + 1)) := by
        have h := cube_rank hx
        gcongr
      _ = (f : ℝ) * x ^ 61 * (1 : ℝ) * (log p + 1) := by ring
      _ ≤ _ := by gcongr; linarith

theorem fixedErrors_bound {Q x f n : ℕ} {w : ImageWindow} {c : ℕ → ℝ}
    (hx : 8 ≤ x) (hn : 61 ≤ n) (hH : log (boxes Q f x) ≤ x) (ho : 0 ≤ w.o) (hm : 0 ≤ w.m)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, 0 ≤ c p) :
    fixedErrors Q n x f w P c ≤ fixedConstant P c * (w.m * f * x ^ n * (w.o + 1)) := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := P) fun p hp =>
    fixed_prime_bound hx hn hH (hP p hp) ho (hc p hp))
    (by positivity : 0 ≤ 2 * w.m)).trans_eq
  rw [← Finset.mul_sum, fixedConstant]
  ring

theorem fixedConstant_nonneg {P : Finset ℕ} {c : ℕ → ℝ} (hc : ∀ p ∈ P, 0 ≤ c p) :
    0 ≤ fixedConstant P c := by
  apply mul_nonneg (by norm_num)
  exact sum_nonneg fun p hp =>
    add_nonneg (mul_nonneg (hc p hp) (log_natCast_nonneg p))
      (add_nonneg (log_natCast_nonneg p) zero_le_one)

theorem tendsto_D : Tendsto D atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact tendsto_atTop_mono (fun x => (D_bounds x).1)
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_W)

/-- The finite allowance used in `EvaluatedWindow` follows from the two
unscaled error sums. The set of good primes can vary arbitrarily with x.
The fixed primes and their constants do not vary. -/
theorem finite_allowance {Q n : ℕ} {C : ℝ} {P : Finset ℕ} {c : ℕ → ℝ}
    (hQ : 0 < Q) (hn : 61 ≤ n) (hP : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, 0 ≤ c p)
    (hC : 6 + fixedConstant P c ≤ C) :
    ∀ᶠ x in atTop, ∀ (w : ImageWindow) (f : ℕ) (G : Finset ℕ),
      1 ≤ f → (f : ℝ) ≤ C * T x → 0 ≤ w.m → 0 ≤ w.o → 0 < w.Y → 0 ≤ w.A → w.A ≤ f →
      (∀ p ∈ G, p.Prime) →
      |w.finiteError| ≤ goodErrors Q x f w G + fixedErrors Q n x f w P c →
      |w.finiteError| ≤ C * (w.scale * ((1 + log w.Y) ^ 2 / D x) +
        w.m * f * x ^ n * (w.o + w.Y)) := by
  have hfc := fixedConstant_nonneg hc
  have hC' : 0 < C := by linarith
  filter_upwards [log_boxes_bound hQ hC', tendsto_D.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 8] with x hH hD hx
  intro w f G hf hft hm ho hY hA hAf hG he
  have hbox := hH f hf hft
  have hS : 0 ≤ w.scale * ((1 + log w.Y) ^ 2 / D x) := by
    unfold ImageWindow.scale
    positivity
  have hy : (1 : ℝ) ≤ w.Y := by exact_mod_cast hY
  apply (he.trans (add_le_add (goodErrors_bound hx hn hD hY hbox hm hA hAf G hG)
    (fixedErrors_bound hx hn hbox ho hm P hP hc))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ho) (by positivity))) (by norm_num)
  · apply mul_le_mul_of_nonneg_left _ hfc
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy)
      (by positivity)).trans (le_add_of_nonneg_left hS)

/-- The per-edge archimedean loss and the short source loss. An
additional polynomial cost can be included in the per-edge term x^j.
It suffices to increase the polynomial exponent by one. -/
theorem arch_allowance {Q j n : ℕ} {C c : ℝ} (hQ : 0 < Q) (hj : 6 ≤ j)
    (hn : j + 1 ≤ n) (hc : 0 ≤ c) (hC : 3 * c ≤ C) :
    ∀ᶠ x in atTop, ∀ (w : ImageWindow) (f : ℝ),
      1 ≤ f → 1 ≤ w.m → 0 ≤ w.o →
      |w.archError| ≤ c * (w.m * (f * (k x * w.o + x ^ j) * L Q x + x ^ j) +
        (f * w.a + f * k x) * log x) →
      |w.archError| ≤ C * (w.m * f * x ^ n * (w.o + 1) + f * w.a * log x) := by
  filter_upwards [five_L_le_x hQ, log_x_le_L hQ, eventually_ge_atTop 4] with x hL hl hx
  intro w f hf hm ho he
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hL' := L_one hQ x
  have hLx : L Q x ≤ x := by linarith
  have hk : (k x : ℝ) ≤ (x : ℝ) ^ j := by
    apply le_trans _ (pow_le_pow_right₀ hx' hj)
    exact_mod_cast (k_bounds hx).2
  have hxj : (x : ℝ) ^ j * L Q x ≤ (x : ℝ) ^ n := by
    apply (mul_le_mul_of_nonneg_left hLx (by positivity : 0 ≤ (x : ℝ) ^ j)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ hx' hn
  have h₁ : f * (k x * w.o + x ^ j) * L Q x ≤ f * x ^ n * (w.o + 1) := by
    calc
      _ ≤ f * ((x : ℝ) ^ j * w.o + x ^ j) * L Q x := by gcongr
      _ = f * (x ^ j * L Q x) * (w.o + 1) := by ring
      _ ≤ _ := by gcongr
  have h₂ : (x : ℝ) ^ j ≤ f * x ^ n * (w.o + 1) := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (by linarith))
    exact (pow_le_pow_right₀ hx' (show j ≤ n by omega)).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have hl' := log_natCast_nonneg x
  have h₃ : f * k x * log x ≤ w.m * (f * x ^ n * (w.o + 1)) := by
    calc
      _ ≤ f * x ^ j * L Q x := by gcongr
      _ = f * (x ^ j * L Q x) := by ring
      _ ≤ f * x ^ n := by gcongr
      _ ≤ f * x ^ n * (w.o + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hm
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_comm 3 c, mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ hc
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (zero_le_one.trans hm)
  linarith only [h₃, h₄, show 0 ≤ f * w.a * log x by positivity]

end Colmez.Scales
