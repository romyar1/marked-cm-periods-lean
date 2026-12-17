import ColmezArithmetic.RankWeylLog

/-!
# The noncompact factors in the degree product

Each tail column has k−1 cross differences at least o. Every
positive difference has logarithm at most log o + 1/m when
m(k + 2mH) ≤ o. These bounds avoid counting any nonpositive pair.
-/
noncomputable section
open New Real Finset
open scoped Classical
namespace Colmez.RankChain

variable {k m o H : ℕ}

private theorem log_near {d : ℕ} (ho : 0 < o) (hm : 0 < m) (hd : m*d ≤ o) :
    log ((o : ℝ) + d) ≤ log o + (m : ℝ)⁻¹ := by
  have he : (m : ℝ) * d ≤ o := by exact_mod_cast hd
  have ht : (o : ℝ) + d ≤ o * (1 + (m : ℝ)⁻¹) := by
    rw [mul_add, mul_one, add_le_add_iff_left, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact he
  refine (log_le_log (by positivity) ht).trans ?_
  rw [log_mul (by positivity) (by positivity)]
  have := log_le_sub_one_of_pos (by positivity : 0 < 1 + (m : ℝ)⁻¹)
  linarith

private theorem column_bound {a b : ℤ} (ho : 0 < o) (hm : 0 < m)
    (hd : m * (k + 2*m*H) ≤ o) (h : a - b ≤ 2 * (↑(o + (k + 2*m*H)) : ℤ)) :
    (if b < a then log (((a : ℝ) - b) / 2) else 0) ≤ log o + (m : ℝ)⁻¹ := by
  by_cases he : b < a
  · rw [ite_eq_left he]
    have hp : (b : ℝ) < a := by exact_mod_cast he
    refine le_trans (log_le_log (by linarith) ?_) (log_near ho hm hd)
    have hh : (a : ℝ) - b ≤ 2 * (↑(o + (k + 2*m*H) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_add] at hh
    linarith
  · rw [ite_eq_right he]
    exact add_nonneg (log_natCast_nonneg _) (by positivity)

theorem column_tail (ho : 0 < o) (hk : k ≤ H) (hd : m * (k + 2*m*H) ≤ o) (j : Fin m) :
    column (initial o H : Start k m → ℤ) (.inr j) ∈
      Set.Icc ((↑(k-1 : ℕ) : ℝ) * log o) (↑(k-1+m : ℕ) * (log o + (m : ℝ)⁻¹)) := by
  let p := (initial o H : Start k m → ℤ)
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hu := Nat.mul_le_mul_right H (show 2*j.val+2 ≤ 2*m by omega)
  have hl := Nat.mul_le_mul_right H (show 2 ≤ 2*j.val+2 by omega)
  constructor
  · have h₁ (i : Fin (k-1)) :
        log o ≤ (if p (.inr j) < p (.inl i) then
          log (((p (.inl i) : ℝ) - p (.inr j)) / 2) else 0) := by
      have h : 2 * (o : ℤ) ≤ p (.inl i) - p (.inr j) := by simp only [p,initial]; omega
      have h' : 2 * (o : ℝ) ≤ p (.inl i) - p (.inr j) := by exact_mod_cast h
      rw [ite_eq_left (by omega)]
      exact log_le_log (by positivity) (by linarith)
    have h₂ (i : Fin m) :
        0 ≤ (if p (.inr j) < p (.inr i) then
          log (((p (.inr i) : ℝ) - p (.inr j)) / 2) else 0) := by
      split_ifs with h
      · have he : 2 ≤ p (.inr i) - p (.inr j) := by simp only [p,initial] at *; omega
        have he' : 2 ≤ (p (.inr i) : ℝ) - p (.inr j) := by exact_mod_cast he
        exact log_nonneg (by linarith)
      · exact le_rfl
    rw [column, Fintype.sum_sum_type]
    have h₃ := sum_le_sum (s := univ) (fun i _ ↦ h₁ i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₃
    exact le_add_of_le_of_nonneg h₃ (sum_nonneg (fun i _ ↦ h₂ i))
  · refine le_trans (sum_le_sum (g := fun _ ↦ log o + (m : ℝ)⁻¹) (fun i _ ↦
      column_bound ho hm hd ?_)) ?_
    · cases i <;> simp only [initial] <;> omega
    · rw [sum_const, card_univ, start_card, nsmul_eq_mul]

end Colmez.RankChain
