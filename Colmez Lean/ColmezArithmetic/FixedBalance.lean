import ColmezArithmetic.FixedSplit
import Mathlib.Tactic.Ring

/-!
# Multiplicative projections onto the three ranges of weights

The two cancelling factors and the remaining weight-zero series
commute with products of normalized series and with diagonal changes
of variables. In particular, integral comparison factors remain
integral when separated by the sign of the grading.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ R : Type} [DecidableEq σ] [CommRing R] {w : (σ →₀ ℕ) →+ ℤ}
    {F G : MvPowerSeries σ R}

omit [DecidableEq σ] in
theorem Positive.mul (hf : Positive w F) (hg : Positive w G) : Positive w (F * G) := by
  classical
  intro d hd hw
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have he : i + j = d := mem_antidiagonal.mp hij
  subst d
  rw [map_add] at hw
  by_cases hi : i = 0
  · subst i
    simp only [zero_add, map_zero] at hd hw
    exact mul_eq_zero_of_right _ (hg _ hd hw)
  by_cases hj : j = 0
  · subst j
    simp only [add_zero, map_zero] at hw
    exact mul_eq_zero_of_left (hf _ hi hw) _
  rcases le_or_gt (w i) 0 with h | h
  · exact mul_eq_zero_of_left (hf _ hi h) _
  · exact mul_eq_zero_of_right _ (hg j hj (by omega))

omit [DecidableEq σ] in
theorem Nonpositive.mul (hf : Nonpositive w F) (hg : Nonpositive w G) :
    Nonpositive w (F * G) := by
  classical
  intro d hw
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have he : i + j = d := mem_antidiagonal.mp hij
  subst d
  rw [map_add] at hw
  rcases le_or_gt (w i) 0 with h | h
  · exact mul_eq_zero_of_right _ (hg j (by omega))
  · exact mul_eq_zero_of_left (hf _ h) _

omit [DecidableEq σ] in
theorem Positive.opposite (hf : Positive w F) : Nonpositive (-w) F := by
  intro d hd
  rw [AddMonoidHom.neg_apply, neg_pos] at hd
  exact hf d (fun h => by subst d; simp at hd) hd.le

variable (w)

theorem cancel_mul (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1) :
    cancelPositive w (F * G) = cancelPositive w F * cancelPositive w G := by
  apply cancel_unique _ _ _ (by simp [hf, hg]) (by simp)
    ((cancel_positive _ _).mul (cancel_positive _ _))
  rw [mul_mul_mul_comm]
  exact (cancelled _ _ hf).mul (cancelled _ _ hg)

omit [DecidableEq σ] in
@[simp] theorem rescale_origin (a : σ → R) (F : MvPowerSeries σ R) :
    constantCoeff (rescale a F) = F.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

theorem cancel_rescale (hf : F.constantCoeff = 1) (a : σ → R) :
    cancelPositive w (rescale a F) = rescale a (cancelPositive w F) := by
  refine cancel_unique _ _ _ (by simp [hf]) (by simp) ?_ ?_
  · intro d hd hw
    rw [coeff_rescale, cancel_positive _ _ _ hd hw, mul_zero]
  · rw [← map_mul]
    intro d hd
    rw [coeff_rescale, cancelled _ _ hf _ hd, mul_zero]

def balanced (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  F * cancelPositive w F * cancelPositive (-w) F

theorem balanced_support (hf : F.constantCoeff = 1) {d : σ →₀ ℕ} (hd : w d ≠ 0) :
    coeff d (balanced w F) = 0 := by
  rcases lt_or_gt_of_ne hd with h | h
  · rw [balanced, mul_right_comm]
    exact ((cancelled (-w) _ hf).mul (cancel_positive w F).opposite) d
      (by rw [AddMonoidHom.neg_apply, neg_pos]; exact h)
  · have hn : Nonpositive w (cancelPositive (-w) F) := by
      simpa using (cancel_positive (-w) F).opposite
    exact ((cancelled w _ hf).mul hn) d h

@[simp] theorem balanced_origin (F : MvPowerSeries σ R) :
    constantCoeff (balanced w F) = F.constantCoeff := by simp [balanced]

theorem balanced_mul (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1) :
    balanced w (F * G) = balanced w F * balanced w G := by
  simp only [balanced, cancel_mul _ hf hg]
  ring

theorem balanced_rescale (hf : F.constantCoeff = 1) (a : σ → R) :
    balanced w (rescale a F) = rescale a (balanced w F) := by
  simp only [balanced, cancel_rescale _ hf, map_mul]

end Colmez.Local.Fixed
