import ColmezArithmetic.PeriodRelations
import SharedLean.IntegralRelations

/-!
# A multiplicative form of the period input

This is equivalent to the unrestricted comparison hypothesis.
If an integral combination of the rational marked functions vanishes,
the corresponding product of positive normalized period values should
be one. This criterion does not mention a linear functional.
-/
noncomputable section
open SharedLean SharedLean.CM NumberField
open scoped Classical Real
namespace Colmez
variable (ω : Qbar →ₐ[ℚ] ℂ)

def MarkedProducts : Prop :=
  ∀ (s : Finset (Subtype (PeriodEntry ω))) (m : Subtype (PeriodEntry ω) → ℤ),
    (∀ g, ∑ i ∈ s, (m i : ℚ) * i.val.1 g = 0) →
    ∏ i ∈ s, Real.exp i.val.2 ^ m i = 1

theorem markedProducts_iff : MarkedProducts ω ↔ PeriodRelations ω := by
  unfold PeriodRelations
  rw [ScalarRelations.respects_iff_integral]
  have eq (s : Finset (Subtype (PeriodEntry ω))) (m : Subtype (PeriodEntry ω) → ℤ) :
      (∏ i ∈ s, Real.exp i.val.2 ^ m i = 1) ↔
      (∑ i ∈ s, (m i : ℂ) * (i.val.2 : ℂ) = 0) := by
    have he : (∏ i ∈ s, Real.exp i.val.2 ^ m i) =
        Real.exp (∑ i ∈ s, (m i : ℝ) * i.val.2) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.exp_log (zpow_pos (Real.exp_pos _) (m i)),Real.log_zpow,Real.log_exp]
    rw [he,Real.exp_eq_one_iff]
    have hc : ((∑ i ∈ s, (m i : ℝ) * i.val.2 : ℝ) : ℂ) =
        ∑ i ∈ s, (m i : ℂ) * (i.val.2 : ℂ) := by simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
    rw [← hc,Complex.ofReal_eq_zero]
  exact ⟨fun h s m hm => (eq s m).mp (h s m hm),fun h s m hm => (eq s m).mpr (h s m hm)⟩

theorem MarkedProducts.period (h : MarkedProducts ω) :
    ∃ P : AbsolutePeriod, P 1 = (Real.log (2 * π) : ℂ) ∧ PeriodRatios ω P :=
  ((markedProducts_iff ω).mp h).exists_period

end Colmez
