import ColmezArithmetic.FixedBalance
import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Integral factors and contracting coefficient comparisons

A comparison whose second side strictly contracts every nonzero
nonconstant coefficient forces integrality. The proof is triangular
in the multi-index and uses the full valuation ring.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ K : Type} [DecidableEq σ] [NormedField K] [IsUltrametricDist K]
    {F G : MvPowerSeries σ K} {d : σ →₀ ℕ}

def Integral (F : MvPowerSeries σ K) : Prop := ∀ d, ‖coeff d F‖ ≤ 1

theorem Integral.lower_le (hf : Integral F) (hg : ∀ i < d, ‖coeff i G‖ ≤ 1) :
    ‖lower F G d‖ ≤ 1 := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro x _
  split
  · rename_i h
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _ h)
  · simp

omit [DecidableEq σ] in
theorem Integral.mul (hf : Integral F) (hg : Integral G) : Integral (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro x _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _)

theorem Integral.inv (hf : Integral F) (hF : F.constantCoeff = 1) : Integral F⁻¹ := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have h := triangular F F⁻¹ hF d
    rw [MvPowerSeries.mul_inv_cancel _ (by simp [hF]), eq_comm, ← eq_sub_iff_add_eq] at h
    rw [h, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le (by rw [coeff_one]; split <;> simp) (hf.lower_le ih)

variable (w : (σ →₀ ℕ) →+ ℤ)

theorem Integral.cancel (hf : Integral F) : Integral (cancelPositive w F) := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    rw [coeff_cancelPositive]
    split
    · simp
    split
    · rw [norm_neg]
      exact hf.lower_le ih
    · simp

theorem Integral.balance (hf : Integral F) : Integral (balanced w F) :=
  (hf.mul (hf.cancel w)).mul (hf.cancel (-w))

/-- A multiplicative comparison with a normalized integral unit. -/
def Equivalent (F G : MvPowerSeries σ K) : Prop :=
  ∃ U : MvPowerSeries σ K, U.constantCoeff = 1 ∧ Integral U ∧ F = U * G

namespace Equivalent

theorem symm (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨U, hU, hu, rfl⟩ := h
  refine ⟨U⁻¹, by simp [hU], hu.inv hU, ?_⟩
  rw [← mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp [hU]), one_mul]

omit [DecidableEq σ] in
theorem trans {H : MvPowerSeries σ K} (h : Equivalent F G) (k : Equivalent G H) :
    Equivalent F H := by
  obtain ⟨U, hU, hu, rfl⟩ := h
  obtain ⟨V, hV, hv, rfl⟩ := k
  exact ⟨U * V, by simp [hU, hV], hu.mul hv, (mul_assoc ..).symm⟩

theorem cancel (h : Equivalent F G) (hG : G.constantCoeff = 1) :
    Equivalent (cancelPositive w F) (cancelPositive w G) := by
  obtain ⟨U, hU, hu, rfl⟩ := h
  exact ⟨_, origin_cancelPositive w U, hu.cancel w, cancel_mul w hU hG⟩

theorem balance (h : Equivalent F G) (hG : G.constantCoeff = 1) :
    Equivalent (balanced w F) (balanced w G) := by
  obtain ⟨U, hU, hu, rfl⟩ := h
  exact ⟨_, (balanced_origin w U).trans hU, hu.balance w, balanced_mul w hU hG⟩

/-- If G contracts each nonconstant coefficient of F and has no new
support, all coefficients of F are integral. -/
theorem contract (h : Equivalent F G) (hF : F.constantCoeff = 1)
    (hc : ∀ i : σ →₀ ℕ, i ≠ 0 → coeff i G = 0 ∨ ‖coeff i G‖ < ‖coeff i F‖) :
    Integral F := by
  obtain ⟨U, hU, hu, he⟩ := h
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd : d = 0
    · subst d; simp [hF]
    have hG : G.constantCoeff = 1 := by simpa [he, hU] using hF
    have hl : ‖lower U G d‖ ≤ 1 := by
      apply hu.lower_le
      intro i hi
      by_cases hz : i = 0
      · subst i; simp [hG]
      rcases hc i hz with h | h
      · simp [h]
      · exact h.le.trans (ih i hi)
    have he' : coeff d F = coeff d G + lower U G d := by rw [he, triangular _ _ hU]
    have hb := IsUltrametricDist.norm_add_le_max (coeff d G) (lower U G d)
    rw [← he'] at hb
    rcases hc d hd with h | h
    · rw [h, norm_zero, max_eq_right (norm_nonneg _)] at hb
      exact hb.trans hl
    · exact ((le_max_iff.mp hb).resolve_left h.not_ge).trans hl

end Equivalent
end Colmez.Local.Fixed
