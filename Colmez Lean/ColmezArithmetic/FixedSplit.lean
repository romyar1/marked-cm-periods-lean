import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Splitting a normalized series by an integral grading

For the fixed-prime argument only the signs of the two block degrees'
difference matter. We construct the unique normalized factor supported
in strictly positive weights that clears all positive weights of F.
The recursion uses the proper lower indices of the additive antidiagonal,
as in the formal inverse in Mathlib.RingTheory.MvPowerSeries.Inverse.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ R : Type} [DecidableEq σ] [CommRing R]
    (w : (σ →₀ ℕ) →+ ℤ) (F P : MvPowerSeries σ R)

def lower (d : σ →₀ ℕ) : R :=
  ∑ x ∈ antidiagonal d, if x.2 < d then coeff x.1 F * coeff x.2 P else 0

/-- Extracting the coefficient of P itself from the convolution. -/
theorem triangular (hF : F.constantCoeff = 1) (d : σ →₀ ℕ) :
    coeff d (F * P) = coeff d P + lower F P d := by
  have h : ((0 : σ →₀ ℕ), d) ∈ antidiagonal d := mem_antidiagonal.mpr (zero_add _)
  rw [coeff_mul, lower, ← Finset.insert_erase h,
    Finset.sum_insert (notMem_erase _ _), Finset.sum_insert (notMem_erase _ _),
    coeff_zero_eq_constantCoeff_apply, hF, one_mul, ite_eq_right (lt_irrefl d), zero_add]
  congr 1
  refine sum_congr rfl ?_
  rintro ⟨i, j⟩ hij
  rw [mem_erase, mem_antidiagonal] at hij
  obtain ⟨hn, rfl⟩ := hij
  rw [ite_eq_left]
  apply lt_add_of_pos_left
  exact pos_iff_ne_zero.mpr fun he => by change i = 0 at he; subst i; simp at hn

def cancelPositive : MvPowerSeries σ R
  | d => if d = 0 then 1 else
    if 0 < w d then
      -∑ x ∈ antidiagonal d, if _ : x.2 < d then coeff x.1 F * cancelPositive x.2 else 0
    else 0
termination_by d => d

theorem coeff_cancelPositive (d : σ →₀ ℕ) :
    coeff d (cancelPositive w F) =
      if d = 0 then 1 else if 0 < w d then -lower F (cancelPositive w F) d else 0 := by
  change cancelPositive w F d = _
  rw [cancelPositive]
  simp only [lower, dite_eq_ite]
  rfl

@[simp] theorem origin_cancelPositive : (cancelPositive w F).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cancelPositive, ite_eq_left rfl]

/-- Positive support excludes the constant term from the condition. -/
def Positive : Prop := ∀ d : σ →₀ ℕ, d ≠ 0 → w d ≤ 0 → coeff d P = 0

def Nonpositive : Prop := ∀ d : σ →₀ ℕ, 0 < w d → coeff d P = 0

theorem cancel_positive : Positive w (cancelPositive w F) := by
  intro d hd hw
  rw [coeff_cancelPositive, ite_eq_right hd, ite_eq_right (not_lt.mpr hw)]

theorem cancelled (hF : F.constantCoeff = 1) :
    Nonpositive w (F * cancelPositive w F) := by
  intro d hd
  have hne : d ≠ 0 := fun h => by subst d; simp at hd
  rw [triangular _ _ hF, coeff_cancelPositive, ite_eq_right hne, ite_eq_left hd, neg_add_cancel]

theorem cancel_unique (hF : F.constantCoeff = 1) (hP : P.constantCoeff = 1)
    (hp : Positive w P) (hc : Nonpositive w (F * P)) : cancelPositive w F = P := by
  ext d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    rw [coeff_cancelPositive]
    split
    · subst d; simp [hP]
    · rename_i hne
      split
      · rename_i hpos
        have he := hc d hpos
        rw [triangular _ _ hF, add_eq_zero_iff_eq_neg] at he
        rw [he]
        apply congrArg Neg.neg
        refine sum_congr rfl fun x _ => ?_
        split
        · rename_i hx; rw [ih _ hx]
        · rfl
      · exact (hp _ hne (le_of_not_gt ‹_›)).symm

end Colmez.Local.Fixed
