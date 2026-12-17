import Colmez.RankSource
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Cost of the short source from §4

The restriction to the simultaneous scalar-trace kernel already pays
the factor 4^f in `RankSource.rank_and_short_images`. Here we retain
that factor and convert the resulting pointwise squared bound into the
input and size estimates used by the archimedean window.
-/

noncomputable section
namespace Colmez.Arch

open Real TraceKernel RankSource

/-- The contribution before the first edge, with A long places. -/
def shortCost (D f k A a : ℕ) :=
  f * log 4 + (6 * (f * k + A * a) : ℕ) * log (2 * (D : ℝ) * f * k)

variable {D f k A a : ℕ}

theorem short_exp (hD : 0 < D) (hf : 0 < f) (hk : 0 < k) :
    exp (shortCost D f k A a) = 4 ^ f * shortBound D f k (A * a) := by
  rw [shortCost, exp_add, exp_nat_mul, exp_nat_mul, exp_log (by norm_num),
    exp_log (by positivity), shortBound]

theorem short_input {V I : Type*} [AddCommGroup V] (G : Gauges V I)
    (hD : 0 < D) (hf : 0 < f) (hk : 0 < k)
    {v : V} (hv : v ∈ G.short (4 ^ f * shortBound D f k (A * a))) (i : I) :
    G.size i v ≤ exp (shortCost D f k A a / 2) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, short_exp hD hf hk]
  exact hv.2 i

/-- An explicit constant for the source allowance, uniform in all
parameters whose sizes are bounded by the indicated powers of x. -/
theorem short_size {x n : ℕ} (hx : 2 ≤ x)
    (hD : 0 < D) (hf : 0 < f) (hk : 0 < k)
    (hDx : D ≤ x ^ n) (hfx : f ≤ x ^ n) (hkx : k ≤ x ^ n)
    (hA : A ≤ f) (ha : k ≤ a) :
    |shortCost D f k A a| ≤ (2 + 12 * (1 + 3 * (n : ℝ))) * (f * (a : ℝ) * log x) := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog : 0 ≤ log (x : ℝ) := log_nonneg (by linarith)
  have h4 : log 4 ≤ 2 * log x := by
    have h := log_le_log (by norm_num) hx'
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    linarith
  have h₁ : 1 ≤ 2 * (D : ℝ) * f * k := by
    exact_mod_cast (show 1 ≤ 2 * D * f * k from Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos two_pos hD) hf) hk)
  have h₂ : 2 * (D : ℝ) * f * k ≤ x ^ (1 + 3 * n) := by
    have h : 2 * D * f * k ≤ x * x ^ n * x ^ n * x ^ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hDx) hfx) hkx
    have he : x * x ^ n * x ^ n * x ^ n = x ^ (1 + 3 * n) := by
      rw [pow_add, pow_one, pow_mul', pow_succ, sq]
      ring
    exact_mod_cast h.trans_eq he
  have h₃ := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  rw [log_pow] at h₃
  have h₄ : 6 * (f * k + A * a) ≤ 12 * (f * a) := by
    have h := Nat.mul_le_mul_left f ha
    have h' := Nat.mul_le_mul_right a hA
    omega
  have h₅ : (f : ℝ) ≤ f * (a : ℝ) := by
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk.trans_le ha)
  unfold shortCost
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
    (mul_nonneg (by positivity) (log_nonneg h₁)))]
  have ht := mul_le_mul h₅ h4 (log_nonneg (by norm_num)) (by positivity)
  have hu := mul_le_mul (Nat.cast_le.mpr h₄ : (↑(6 * (f * k + A * a) : ℕ) : ℝ) ≤ _)
    h₃ (log_nonneg h₁) (by positivity)
  apply (add_le_add ht hu).trans_eq
  push_cast
  ring

end Colmez.Arch
