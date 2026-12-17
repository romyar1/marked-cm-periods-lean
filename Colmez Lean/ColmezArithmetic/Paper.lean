import ColmezArithmetic.GeometricPeriod
import SharedLean.CM.MarkedSquares

/-! The period theorem and height corollary from the cited average. -/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez

def PeriodAndHeight : Prop :=
  (∃ P : AbsolutePeriod, ∀ ω : Qbar →ₐ[ℚ] ℂ, GeometricPeriod ω P) ∧
  (∀ (ω : Qbar →ₐ[ℚ] ℂ) (P : AbsolutePeriod), GeometricPeriod ω P → AllPeriods P) ∧
  AllHeights

theorem colmez_paper (avg : GaloisMeans) : PeriodAndHeight := by
  obtain ⟨⟨P,_,hP,_⟩,hh⟩ := colmez_from_means avg
  refine ⟨⟨P,fun ω => CompatibleRatios.geometric (hP ω)⟩,?_,hh⟩
  intro ω Q hQ K _ _ _ _ j
  exact hQ.formula j ((meanFormula_iff_upperBound K).mp (avg K))

end Colmez
