import ColmezArithmetic.RankChosenPair
import ColmezArithmetic.RankBesselScales

/-!
# The filling inequalities for the selected split levels

The tighter logarithmic intervals give the two-sided bounds on each
level prime and on their product, and place the terminal prime above 5.
-/
noncomputable section
open New NumberField Real
open scoped Classical
namespace Colmez.Scales.SplitLevels

variable {F E : Type} [Field F] [NumberField F] [Field E] [CMType E]
    {C Q x : ℕ} (l : SplitLevels F E C Q x) (hQ : 0 < Q)

theorem log_prime (i : Fin 2) : log (l.auxiliaryPrime i) ∈ Set.Icc (10 * L Q x) (11 * L Q x) := by
  fin_cases i
  · exact l.first_log
  · exact l.second_log

include hQ

theorem prime_size (i : Fin 2) :
    (b Q x : ℝ) ^ 10 ≤ l.auxiliaryPrime i ∧ (l.auxiliaryPrime i : ℝ) ≤ (b Q x : ℝ) ^ 11 := by
  have hp := (l.prime_ne_N i).1.pos
  have hb := b_pos hQ x
  obtain ⟨h₁,h₂⟩ := l.log_prime i
  constructor
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    exact h₁
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    exact h₂

theorem product_size : (b Q x : ℝ) ^ 19 ≤ ((l.p₀ * l.p₁ : ℕ) : ℝ) ∧
    ((l.p₀ * l.p₁ : ℕ) : ℝ) ≤ (b Q x : ℝ) ^ 23 := by
  have hp := Nat.mul_pos l.first.prime.pos l.second.prime.pos
  have hb := b_pos hQ x
  obtain ⟨h₁,h₂⟩ := l.product_log
  have h := L_one hQ x
  constructor
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    change 19 * L Q x ≤ _
    linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    change _ ≤ 23 * L Q x
    linarith

theorem terminal_lower (h : ArchSize Q x) : (5 : ℝ) ≤ l.N := by
  have h₁ : b Q x ^ 10 ≤ l.p₀ := by exact_mod_cast (l.prime_size hQ 0).1
  have h₂ := Nat.le_self_pow (by decide : 10 ≠ 0) (b Q x)
  have h₃ := h.bessel_large
  have h₄ := h.large
  have h₅ := l.first_lt_second.trans l.second_lt_terminal
  exact_mod_cast (show 5 ≤ l.N by omega)

end Colmez.Scales.SplitLevels
