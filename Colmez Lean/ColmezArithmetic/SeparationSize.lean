import ColmezArithmetic.StageArch

/-!
# Uniform bounds for the archimedean data of a marked stage

The powers used below are coarse. The fixed degree and different
constants are absorbed by x. The growth of Y then absorbs the full
radius for the class codes, including the factors involving the field
degree. The estimates hold for every choice of the three split primes.
-/

noncomputable section
open NumberField SharedLean.CM Finset Real Filter Topology
open scoped Classical
set_option exponentiation.threshold 500
set_option maxRecDepth 4096

namespace Colmez.Scales

private theorem mul_power_bound {x u v m n : ℕ} (hu : u ≤ x ^ m) (hv : v ≤ x ^ n) :
    u * v ≤ x ^ (m + n) := by
  rw [pow_add]
  exact Nat.mul_le_mul hu hv

private theorem power_bound {x u m : ℕ} (hu : u ≤ x ^ m) (n : ℕ) :
    u ^ n ≤ x ^ (m * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hu n

private theorem succ_power_bound {x u m : ℕ} (hx : 2 ≤ x) (hu : u ≤ x ^ m) :
    1 + u ≤ x ^ (m + 1) := by
  have h : 1 ≤ x ^ m := one_le_pow₀ (show 1 ≤ x by omega)
  rw [pow_succ]
  exact (show 1 + u ≤ x ^ m * 2 by omega).trans (Nat.mul_le_mul_left _ hx)

theorem T_upper {x : ℕ} (hx : 243 ≤ x) : T x ≤ x ^ 45 := by
  have h₁ : m x ^ 22 ≤ x ^ 22 := Nat.pow_le_pow_left (m_le_x (by omega)) 22
  have h₂ : 3 ^ 5 ≤ x ^ 1 := by rw [pow_one]; exact hx
  have h := q_bound 1 x
  rw [q, one_mul, one_mul] at h
  exact h.trans (mul_power_bound h₁ (mul_power_bound h₁ h₂))

theorem rows_upper {x j : ℕ} (hx : 8 ≤ x) (hj : j ≤ m x) :
    Fintype.card (Rows x j) ≤ x ^ 8 := by
  rw [Fintype.card_fin]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _).trans (rank_bound hx)

theorem height_upper {x : ℕ} (hx : 8 ≤ x) : R x ^ 8 ≤ x ^ 48 := by
  have h := (R_bounds (by omega : 1 ≤ x)).2
  have he : R x ≤ x ^ 6 := by
    rw [pow_succ']
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  exact power_bound he 8

theorem class_radius_upper {x f r N : ℕ} (hx : 8 ≤ x) (hf : f ≤ x ^ 46)
    (hr : r ≤ x ^ 8) (hN : N ≤ x ^ 46) :
    1 + 2 * Arch.Frame.radius f r N ≤ x ^ 400 := by
  have h₂ : 2 ≤ x ^ 1 := by rw [pow_one]; omega
  have h₁ := mul_power_bound (mul_power_bound h₂ hN) (mul_power_bound hf hr)
  have h₃ := succ_power_bound (by omega) (mul_power_bound (mul_power_bound hr hf) hN)
  have h₄ := mul_power_bound (mul_power_bound hr (power_bound h₁ 2)) h₃
  exact (succ_power_bound (by omega) (mul_power_bound h₂ h₄)).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

/-- The numerical estimates used in both the diagram and the Schur edges. -/
structure ArchSize (Q x : ℕ) : Prop where
  large : 243 ≤ x
  lower : x ^ 400 ≤ Y x
  short : Y x ≤ o Q x
  upper : 5 * L Q x ≤ x
  small : log x ≤ L Q x

theorem archSize {Q : ℕ} (hQ : 0 < Q) : ∀ᶠ x in atTop, ArchSize Q x := by
  filter_upwards [eventually_ge_atTop 243,
    (pow_div_Y 400).eventually (gt_mem_nhds zero_lt_one), Y_le_o hQ, five_L_le_x hQ,
    log_x_le_L hQ] with x hx hy ho hL hlog
  refine ⟨hx, ?_, ho, hL, hlog⟩
  have h := (div_lt_iff₀ (Nat.cast_pos.mpr (Y_pos x) : (0 : ℝ) < Y x)).mp hy
  rw [one_mul] at h
  exact_mod_cast h.le

namespace ArchSize
variable {Q x : ℕ} (h : ArchSize Q x)
include h

theorem pos : 1 ≤ x := by have := h.large; omega

theorem pos_real : (1 : ℝ) ≤ x := by exact_mod_cast h.pos

theorem weight : x ^ 400 ≤ a Q x := by
  rw [← o_mul_Y]
  exact h.lower.trans (Nat.le_mul_of_pos_left _ ((Y_pos x).trans_le h.short))

theorem weight_large : 243 ≤ a Q x :=
  h.large.trans ((Nat.le_self_pow (by decide : 400 ≠ 0) x).trans h.weight)

theorem log_small (hQ : 0 < Q) {n : ℕ} (hn : n ≤ a Q x ^ 2) : |log n| ≤ x := by
  rw [abs_of_nonneg (log_natCast_nonneg n)]
  rcases n.eq_zero_or_pos with rfl | hn'
  · simp
  apply (log_le_log (Nat.cast_pos.mpr hn') (Nat.cast_le.mpr hn)).trans
  rw [Nat.cast_pow, log_pow, a, Nat.cast_mul, log_mul (Nat.cast_pos.mpr h.pos).ne'
    (Nat.cast_pos.mpr (b_pos hQ x)).ne']
  change (↑(2 : ℕ) : ℝ) * (log x + L Q x) ≤ _
  norm_num
  linarith [h.upper, h.small, L_one hQ x]

theorem budget {n i : ℕ} (hi : i ≤ n) : (x : ℝ) ^ i ≤ (x : ℝ) ^ n :=
  pow_le_pow_right₀ h.pos_real hi

theorem budget_one {n : ℕ} (hn : 1 ≤ n) : (x : ℝ) ≤ (x : ℝ) ^ n := by
  simpa using h.budget hn

theorem budget_nat {n i t : ℕ} (ht : t ≤ x ^ i) (hn : i ≤ n) :
    (t : ℝ) ≤ (x : ℝ) ^ n := by exact_mod_cast ht.trans (Nat.pow_le_pow_right h.pos hn)

theorem weight_log (hQ : 0 < Q) {r : ℕ} (hr : r ≤ x ^ 8) :
    |log (r + (a Q x : ℝ))| ≤ x := by
  have hr' := hr.trans ((Nat.pow_le_pow_right h.pos (by decide : 8 ≤ 400)).trans h.weight)
  have he : r + a Q x ≤ a Q x ^ 2 := by nlinarith [h.weight_large]
  simpa only [Nat.cast_add] using h.log_small hQ he

end ArchSize
end Colmez.Scales
