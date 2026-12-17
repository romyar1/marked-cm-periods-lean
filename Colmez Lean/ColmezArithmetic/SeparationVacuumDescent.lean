import ColmezArithmetic.SeparationVacuumSimilitude

/-!
# Descent of all Taylor coefficients of the rigidified frame

The field is fixed before the degree. A truncated solution with its
top coefficient deleted reduces the descent step to a single nonzero
denominator in that field.
-/

noncomputable section
open New MvPowerSeries Finset
open scoped Classical
namespace Colmez.Vacuum

variable {I : Type} {F G U : MvPowerSeries I ℂ} {q : I → ℂ} {N : ℕ}
    (K : Subfield ℂ)

def DefinedOver (F : MvPowerSeries I ℂ) : Prop := ∀ d, coeff d F ∈ K

variable {K}

theorem DefinedOver.mul (hF : DefinedOver K F) (hG : DefinedOver K G) :
    DefinedOver K (F * G) := by
  intro d
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hF _) (hG _)

theorem DefinedOver.pow (hF : DefinedOver K F) (n : ℕ) : DefinedOver K (F ^ n) := by
  induction n with
  | zero =>
    intro d
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hF

theorem DefinedOver.lift (hF : DefinedOver K F) :
    ∃ A : MvPowerSeries I K, A.map K.subtype = F :=
  ⟨fun d => ⟨coeff d F,hF d⟩, rfl⟩

private theorem lower_agree {d : I →₀ ℕ} (h : ∀ i < d, coeff i F = coeff i G)
    (V : MvPowerSeries I ℂ) : coeff d (V * (F - G)) =
      V.constantCoeff * (coeff d F - coeff d G) := by
  rw [coeff_mul, sum_eq_single ((0 : I →₀ ℕ),d)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_sub]
  · rintro ⟨i,j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    subst d
    have hi : i ≠ 0 := by intro he; subst i; simp at hne
    rw [map_sub, h j (lt_add_of_pos_left _ (pos_iff_ne_zero.mpr hi)), sub_self, mul_zero]
  · simp

theorem frame_descent (h : Separating q N) (hq : ∀ i, q i ∈ K)
    (hf : F.constantCoeff = 1) (hu : U.constantCoeff = 1) (hU : DefinedOver K U)
    (ef : rescale q F = U * F ^ N) : DefinedOver K F := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd : d = 0
    · rw [hd, coeff_zero_eq_constantCoeff_apply, hf]
      exact one_mem _
    let A : MvPowerSeries I ℂ := fun i => if i < d then coeff i F else 0
    have ha : DefinedOver K A := fun i => by
      change (if i < d then coeff i F else 0) ∈ K
      split
      · exact ih i ‹_›
      · exact zero_mem _
    have he (i : I →₀ ℕ) (hi : i < d) : coeff i F = coeff i A := (ite_eq_left hi).symm
    have h0 : A.constantCoeff = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, ← he _ (pos_iff_ne_zero.mpr hd),
        coeff_zero_eq_constantCoeff_apply, hf]
    have ha0 : coeff d A = 0 := ite_eq_right (lt_irrefl _)
    let V := U * ∑ i ∈ range N, F ^ i * A ^ (N - 1 - i)
    have hv : V.constantCoeff = (N : ℂ) := by simp [V,hf,h0,hu]
    have hsub : V * (F - A) = rescale q F - U * A ^ N := by
      rw [ef, ← mul_sub]
      exact (mul_assoc _ _ _).trans (congrArg (U * ·) (geom_sum₂_mul F A N))
    have ht := lower_agree he V
    rw [hsub, map_sub, coeff_rescale, hv, ha0, sub_zero] at ht
    have heq : coeff d F = coeff d (U * A ^ N) / ((d.prod fun i k => q i ^ k) - (N : ℂ)) := by
      apply (eq_div_iff (sub_ne_zero.mpr (h d))).mpr
      linear_combination ht
    rw [heq]
    exact K.div_mem (hU.mul (ha.pow N) d)
      (K.sub_mem (prod_mem fun i _ => pow_mem (hq i) _) (natCast_mem K N))

end Colmez.Vacuum
