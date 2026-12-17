import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-place Schur estimates for the varying weights of §7

The row lengths are the same at all embeddings. The logarithmic tangent
factor is averaged before any upper bound on the short columns is applied.
Only its mean needs to be controlled at the unmarked places.
-/

noncomputable section
namespace Colmez.Arch

open Finset Real

variable {S I : Type*} [Fintype S]

def mean (u : S → ℝ) := (∑ σ, u σ) / Fintype.card S

theorem mean_add (u v : S → ℝ) :
    mean (fun σ => u σ + v σ) = mean u + mean v := by
  rw [mean, sum_add_distrib, add_div]; rfl

theorem mean_mul (c : ℝ) (u : S → ℝ) : mean (fun σ => c * u σ) = c * mean u := by
  rw [mean, ← mul_sum, mul_div_assoc]; rfl

theorem mean_const [Nonempty S] (c : ℝ) : mean (fun _ : S => c) = c := by
  have hn : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mean, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]

theorem mean_sum (s : Finset I) (u : S → I → ℝ) :
    mean (fun σ => ∑ i ∈ s, u σ i) = ∑ i ∈ s, mean (fun σ => u σ i) := by
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem mean_mono {u v : S → ℝ} (h : ∀ σ, u σ ≤ v σ) : mean u ≤ mean v :=
  div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (by positivity)

private theorem sum_log_factorial_le (r : ℕ) (d : ℕ → ℕ) :
    ∑ i ∈ range r, log (d i).factorial ≤ log (∑ i ∈ range r, d i).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, sum_range_succ]
    apply (add_le_add ih (le_refl (log (d r).factorial))).trans
    let n := ∑ i ∈ range r, d i
    have hd : n.factorial * (d r).factorial ∣ (n + d r).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right n (d r))
    have he := Nat.le_of_dvd (Nat.factorial_pos _) hd
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul]
    exact log_le_log (by positivity) (Nat.cast_le.mpr he)

/-- The error in the factorial is charged once per extra box, regardless
of the number of rows. -/
theorem log_factorial_extra {a b H : ℕ} (h : a + b ≤ H) (hH : 0 < H) :
    log (a + b).factorial ≤ log a.factorial + b * log H := by
  have he : (a + b).factorial ≤ a.factorial * H ^ b := by
    have ht := Nat.factorial_mul_descFactorial (Nat.le_add_left b a)
    rw [Nat.add_sub_cancel] at ht
    exact ht.symm.le.trans (Nat.mul_le_mul_left _
      ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left h _)))
  apply (log_le_log (by positivity) (Nat.cast_le.mpr he)).trans_eq
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]

/-- Twice the weighted growth exponent in a single place of the Schur
jet bound. H is the positive dilation parameter. -/
def rows (r H : ℕ) (d : ℕ → ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range r, ((d i : ℝ) / H + log (d i).factorial + d i * u)

theorem rows_le {r H a b : ℕ} {d : ℕ → ℕ} {u : ℝ}
    (hH : 0 < H) (h : ∑ i ∈ range r, d i = a + b) (hb : a + b ≤ H) :
    rows r H d u ≤ log a.factorial + a * u + (1 + b * (log H + u)) := by
  have hf := sum_log_factorial_le r d
  rw [h] at hf
  have he : ((a + b : ℕ) : ℝ) / H ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hH)).mpr (Nat.cast_le.mpr hb)
  simp only [rows, sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, h]
  rw [← div_eq_mul_inv]
  push_cast at he ⊢
  linarith [hf.trans (log_factorial_extra hb hH)]

theorem mean_rows [Nonempty S] (r H : ℕ) (d : ℕ → ℕ) (u : S → ℝ) :
    mean (fun σ => rows r H d (u σ)) = rows r H d (mean u) := by
  unfold rows
  rw [mean_sum]
  exact sum_congr rfl fun i _ => by rw [mean_add, mean_const, mean_mul]

variable [Fintype I] [DecidableEq I]

def layer (r H : ℕ) (d : I → ℕ → ℕ) (u : I → ℝ) := ∑ i, rows r H (d i) (u i)

/-- The extra degrees can depend on the mark. The identity for the
marked mean is used only for the long height-one columns. -/
theorem mean_layer_le [Nonempty S] (marks : Finset I) {r H a E : ℕ}
    (d : I → ℕ → ℕ) (u : S → I → ℝ) {v U : ℝ} (hH : 0 < H) (hU : 0 ≤ U)
    (hd : ∀ i, ∃ b ≤ E, (∑ j ∈ range r, d i j) = (if i ∈ marks then a else 0) + b)
    (htot : ∀ i, ∑ j ∈ range r, d i j ≤ H)
    (hmean : ∀ i ∈ marks, mean (fun σ => u σ i) = v)
    (hbound : ∀ i, mean (fun σ => u σ i) ≤ U) :
    mean (fun σ => layer r H d (u σ)) ≤
      marks.card * (log a.factorial + a * v) + Fintype.card I * (1 + E * (log H + U)) := by
  unfold layer
  rw [mean_sum]
  calc
    _ ≤ ∑ i, ((if i ∈ marks then log a.factorial + a * v else 0) +
        (1 + E * (log H + U))) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨b, hb, hi⟩ := hd i
      have hh := htot i
      rw [hi] at hh
      rw [mean_rows]
      apply (rows_le hH hi hh).trans
      apply add_le_add
      · by_cases hm : i ∈ marks
        · simp [hm, hmean i hm]
        · simp [hm]
      · have hh' := log_natCast_nonneg H
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hbound i))
          (Nat.cast_nonneg b) |>.trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (add_nonneg hh' hU)))
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
        card_univ, nsmul_eq_mul, nsmul_eq_mul]

end Colmez.Arch
