import ColmezArithmetic.SeparationSizeRate

/-!
# Gaussian rates for a finite family of conjugate polarizations

The conjugate skew elements need not all be images of a single
element. Any fixed finite set in the bottom field gives a common
positive lower bound on their positive imaginary parts. Choosing a
rate tending to zero lets the budget be fixed before that finite set.
-/

noncomputable section
open NumberField SharedLean.CM Real Filter Finset
open scoped Classical
namespace Colmez.Vacuum

def stageRate (x : ℕ) : ℝ := 4 * log (((x : ℝ) + 2) / (x + 1))

theorem stageRate_pos (x : ℕ) : 0 < stageRate x := by
  refine mul_pos (by norm_num) (log_pos ?_)
  exact (one_lt_div (by positivity)).mpr (by linarith)

theorem stageRate_cost (x : ℕ) :
    |log (1 - exp (-stageRate x / 4))| = log ((x : ℝ) + 2) := by
  have he : -stageRate x / 4 = -log (((x : ℝ) + 2) / (x + 1)) := by unfold stageRate; ring
  have h : 1 - (((x : ℝ) + 2) / (x + 1))⁻¹ = ((x : ℝ) + 2)⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  rw [he, exp_neg, exp_log (by positivity), h, log_inv, abs_neg, abs_of_nonneg]
  exact log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])

theorem stageRate_budget {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} {a : ChosenBottom S η} (D : ChosenBottom.Budget a) :
    ∀ᶠ x : ℕ in atTop, |log (1 - exp (-stageRate x / 4))| ≤ (x : ℝ) ^ (D.n / 2) := by
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  rw [stageRate_cost]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  exact le_trans (b := (x : ℝ) ^ 2) (by nlinarith)
    (pow_le_pow_right₀ (by linarith) (by have := D.large; omega))

theorem stageRate_small {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℕ in atTop, stageRate x ≤ b := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4 / b))] with x hx
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_sub, mul_one, sub_le_iff_le_add, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  nlinarith [(div_le_iff₀ hb).mp hx]

theorem finite_rates {F : Type} [Field F] [NumberField F] (C : Finset F) :
    ∀ᶠ x : ℕ in atTop, ∀ z ∈ C, ∀ σ : F →+* ℂ, 0 < (σ z).im →
      stageRate x ≤ π * (σ z).im := by
  refine (eventually_all_finset C).mpr fun z _ => ?_
  refine eventually_all.mpr fun σ => ?_
  by_cases hp : 0 < (σ z).im
  · exact (stageRate_small (mul_pos pi_pos hp)).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hp h).elim

end Colmez.Vacuum
