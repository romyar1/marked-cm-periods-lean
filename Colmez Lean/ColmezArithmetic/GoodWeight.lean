import ColmezArithmetic.FixedBalance

/-!
# Projection identities for a single grading

The weight-zero projection fixes its own image and kills every
normalized series whose nonconstant weights have one strict sign.
It also detects the coefficient of the first nonconstant term with
weight zero, provided all lower terms vanish.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ R : Type} [DecidableEq σ] [CommRing R] {w : (σ →₀ ℕ) →+ ℤ}
    {F : MvPowerSeries σ R} {d : σ →₀ ℕ}

theorem cancel_of_nonpositive (hf : F.constantCoeff = 1) (h : Nonpositive w F) :
    cancelPositive w F = 1 := by
  apply cancel_unique _ _ _ hf (by simp)
  · intro i hi _; simp [coeff_one,hi]
  · rw [mul_one]; exact h

theorem balanced_neutral (hf : F.constantCoeff = 1)
    (h : ∀ i, w i ≠ 0 → coeff i F = 0) : balanced w F = F := by
  have h₁ : Nonpositive w F := fun i hi => h i hi.ne'
  have h₂ : Nonpositive (-w) F := by
    intro i hi
    rw [AddMonoidHom.neg_apply,neg_pos] at hi
    exact h i hi.ne
  rw [balanced,cancel_of_nonpositive hf h₁,cancel_of_nonpositive hf h₂,mul_one,mul_one]

theorem balanced_positive (hf : F.constantCoeff = 1) (h : Positive w F) :
    balanced w F = 1 := by
  rw [balanced,cancel_of_nonpositive hf h.opposite,mul_one]
  ext d
  by_cases hd : d = 0
  · subst d; simp [hf]
  rw [coeff_one,ite_eq_right hd]
  rcases le_or_gt (w d) 0 with hw|hw
  · exact (h.mul (cancel_positive w F)) d hd hw
  · exact cancelled w F hf d hw

theorem balanced_negative (hf : F.constantCoeff = 1) (h : Positive (-w) F) :
    balanced w F = 1 := by
  simpa only [balanced,neg_neg,mul_right_comm _ (cancelPositive (-w) F)] using
    balanced_positive hf h

theorem lower_leading (hd : d ≠ 0) (h : ∀ i < d, i ≠ 0 → coeff i F = 0)
    (G : MvPowerSeries σ R) (hg : G.constantCoeff = 1) :
    lower F G d = coeff d F := by
  unfold lower
  rw [sum_eq_single_of_mem (d,(0 : σ →₀ ℕ)) (mem_antidiagonal.mpr (add_zero _)),
    ite_eq_left (pos_iff_ne_zero.mpr hd), coeff_zero_eq_constantCoeff_apply, hg, mul_one]
  rintro ⟨i,j⟩ hij hn
  have he : i + j = d := mem_antidiagonal.mp hij
  subst d
  split
  · rename_i hj
    have hi : i < i + j := lt_add_of_pos_right _ (pos_iff_ne_zero.mpr (by
      intro he; subst j; simp at hn))
    rw [h i hi (by intro he; subst i; simp at hj),zero_mul]
  · rfl

theorem first_negative_part (hf : F.constantCoeff = 1) (h : ∀ i < d, i ≠ 0 → coeff i F = 0) :
    ∀ i < d, i ≠ 0 → coeff i (F * cancelPositive w F) = 0 := by
  intro i hi hn
  by_cases hw : 0 < w i
  · exact cancelled w F hf i hw
  rw [triangular _ _ hf, lower_leading hn (fun j hj => h j (hj.trans hi)) _ (by simp),
    h i hi hn, cancel_positive _ _ i hn (le_of_not_gt hw),add_zero]

theorem balanced_leading (hd : d ≠ 0) (hw : w d = 0) (hf : F.constantCoeff = 1)
    (h : ∀ i < d, i ≠ 0 → coeff i F = 0) : coeff d (balanced w F) = coeff d F := by
  rw [balanced,triangular _ _ (by simp [hf]),lower_leading hd (first_negative_part hf h) _ (by simp),
    cancel_positive _ _ d hd (by simp [hw]),zero_add,triangular _ _ hf,
    lower_leading hd h _ (by simp),cancel_positive _ _ d hd hw.le,zero_add]

end Colmez.Local.Fixed
