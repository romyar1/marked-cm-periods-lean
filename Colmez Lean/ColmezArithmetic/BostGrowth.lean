import ColmezArithmetic.SeparationSizeProfile

/-!
# A quadratic exponential bound in the conductor fits the stage budget
-/

noncomputable section
namespace Colmez.ChosenBottom.Stage

open NumberField SharedLean.CM Real Filter Scales Vacuum
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} {a : ChosenBottom S η}

theorem eventually_conductor_bound {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ x : ℕ in atTop, (q Q x : ℝ) ≤ (x : ℝ) ^ 23 := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (log Q + 44 * log 2 + log 243))] with x hx he
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hq' := q_pos hQ x
  apply (log_le_log_iff (by positivity : 0 < (q Q x : ℝ)) (by positivity : 0 < (x : ℝ) ^ 23)).mp
  rw [log_pow]
  change log Q + 44 * log 2 + log 243 ≤ log x at he
  push_cast
  linarith [log_q_bound hQ hx']

theorem quadratic_allowance (B : Budget a) (C : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ s : a.Stage x,
      C * (q a.Q x : ℝ) ^ 2 ≤ s.f * (x : ℝ) ^ (B.n / 2) := by
  filter_upwards [archSize a.Q_pos,marks_count,eventually_conductor_bound a.Q_pos,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (C * a.Q))]
    with x h hc hq he s
  have ht := (s.marks hc).2.1
  have h₂ : C * (q a.Q x : ℝ) ≤ x * (s.f : ℝ) := by
    rw [q,Nat.cast_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (Nat.cast_nonneg _))
  calc
    _ = (C * (q a.Q x : ℝ)) * q a.Q x := by ring
    _ ≤ (x * (s.f : ℝ)) * (x : ℝ) ^ 23 :=
      mul_le_mul h₂ hq (Nat.cast_nonneg _) (by positivity)
    _ = s.f * (x : ℝ) ^ 24 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.pos_real
      (by have := B.large; omega)) (Nat.cast_nonneg _)

theorem packing_allowance (B : Budget a) :
    ∀ᶠ x : ℕ in atTop, ∀ s : a.Stage x,
      Arch.packing s.f (stageRate x) / 2 ≤ s.f * (x : ℝ) ^ (B.n / 2) := by
  filter_upwards [archSize a.Q_pos,marks_count] with x h hc s
  have hx : (3 : ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by have := h.large; omega)
  have hf : (1 : ℝ) ≤ s.f := by exact_mod_cast (T_pos x).trans_le (s.marks hc).2.1
  have hlog : -log (1 - exp (-stageRate x / 4)) ≤ (x : ℝ) + 1 := by
    refine (neg_le_abs _).trans ?_
    rw [stageRate_cost]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [Arch.packing_linear]
  calc
    _ ≤ (2 * (s.f : ℝ) + 1) * (x + 1 : ℝ) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (by norm_num)
    _ ≤ s.f * (x : ℝ) ^ 2 := by
      have h₁ : (2 * (s.f : ℝ) + 1) ≤ 3 * s.f := by linarith
      have h₂ : 3 * ((x : ℝ) + 1) ≤ 2 * (x : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (x : ℝ) + 1 by positivity),
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg s.f)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.pos_real
      (by have := B.large; omega)) (Nat.cast_nonneg _)

end Colmez.ChosenBottom.Stage
