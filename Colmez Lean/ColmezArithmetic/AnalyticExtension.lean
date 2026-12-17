import ColmezArithmetic.AbsoluteArtin
import ColmezArithmetic.AbsoluteInterpolation
import ColmezArithmetic.HostTheorem

/-!
# A normalized absolute functional realizing the analytic values

Only the values on finite balanced class functions matter. The analytic
construction uses no heights. The subsequent comparison with geometric
period ratios is a separate theorem.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez

theorem stable_constant : StableValue 1 (Real.log (2 * π) : ℂ) := by
  refine ⟨ℚ,inferInstance,inferInstance,inferInstance,IsAlgClosed.lift,1,rfl,?_⟩
  intro L _ _ _ φ
  change artinZ L 0 1 = _
  rw [artinZ_trivial,trivial_log_derivative]

theorem analytic_extension :
    ∃ P : AbsolutePeriod, P 1 = (Real.log (2 * π) : ℂ) ∧ AllPeriods P := by
  obtain ⟨P,hP⟩ := stable_interpolation
  refine ⟨P,hP _ _ stable_constant,?_⟩
  intro K hK hN hC hG j u hc hb
  exact hP (pullAlong j u) _ ⟨K,hK,hN,hG,j,u,rfl,
    fun _ _ _ _ φ => artinZ_balanced_inflation φ hc hb⟩

end Colmez
