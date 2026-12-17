import ColmezArithmetic.RationalPresentation
import ColmezArithmetic.RationalTheorem

/-!
# The analytic value and the Colmez formula on every element of CM⁰

A single finite Galois CM presentation computes the logarithmic derivative
on the inverse class. All presentations give the same value, independently
of the averaged height theorem. The average enters in identifying this
rational-linear map with the geometric functional.
-/
noncomputable section
open NumberField SharedLean.CM SharedLean.ScalarRelations
open scoped Classical
namespace Colmez

/-- The analytic side of Colmez II.2.11(i), with any finite presentation. -/
def HasAnalyticValue (f : CMZero) (z : ℂ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (_ : IsCMField K)
    (j : K →ₐ[ℚ] Qbar) (u : (K ≃ₐ[ℚ] K) → ℂ),
    IsClass u ∧ (conjugation K).Balanced u ∧ castValues ℚ ℂ f.val = pullAlong j u ∧
      z = artinZ K 0 (dual u)

/-- The restriction of the analytic extension to CM⁰. -/
def analyticValue : CMZero →ₗ[ℚ] ℂ :=
  (analytic_extension.choose.restrictScalars ℚ).comp ((castValues ℚ ℂ).comp CMZero.subtype)

theorem analyticValue_eq (f : CMZero)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    (j : K →ₐ[ℚ] Qbar) {u : (K ≃ₐ[ℚ] K) → ℂ} (hc : IsClass u)
    (hb : (conjugation K).Balanced u) (he : castValues ℚ ℂ f.val = pullAlong j u) :
    analyticValue f = artinZ K 0 (dual u) := by
  change analytic_extension.choose (castValues ℚ ℂ f.val) = _
  rw [he]
  exact analytic_extension.choose_spec.2 K j u hc hb

theorem hasAnalyticValue_iff (f : CMZero) (z : ℂ) :
    HasAnalyticValue f z ↔ z = analyticValue f := by
  constructor
  · rintro ⟨K,_,_,_,_,j,u,hc,hb,he,rfl⟩
    exact (analyticValue_eq f j hc hb he).symm
  · rintro rfl
    obtain ⟨K,hK,nK,gK,cK,j,u,hc,hb,he⟩ := (cmZero_iff_fromCMQuotient _).mp f.property
    exact ⟨K,hK,nK,gK,cK,j,u,hc,hb,he,analyticValue_eq f j hc hb he⟩

theorem unique_analyticValue (f : CMZero) : ∃! z, HasAnalyticValue f z :=
  ⟨analyticValue f,(hasAnalyticValue_iff f _).mpr rfl,fun z => (hasAnalyticValue_iff f z).mp⟩

theorem IsColmezHeight.on_CMZero {ω : Qbar →ₐ[ℚ] ℂ} {h : RationalHeight}
    (hh : IsColmezHeight ω h)
    (avg : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K], YuanZhang K) :
    ∀ f : CMZero, (h f : ℂ) = analyticValue f := by
  obtain ⟨P,hP⟩ := exists_complexExtension h
  intro f
  obtain ⟨K,_,_,_,_,j,u,hc,hb,he⟩ := (cmZero_iff_fromCMQuotient _).mp f.property
  rw [← hP f,he,analyticValue_eq f j hc hb he]
  exact hh.formula hP j (avg K) hc hb

/-- Colmez II.2.11 on the rational space, together with the height formula. -/
theorem colmez_on_CMZero
    (avg : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K], YuanZhang K) :
    (∃! ht : RationalHeight, ∀ ω : Qbar →ₐ[ℚ] ℂ, IsColmezHeight ω ht) ∧
    (∀ (ω : Qbar →ₐ[ℚ] ℂ) (ht : RationalHeight), IsColmezHeight ω ht →
      ∀ f : CMZero, (ht f : ℂ) = analyticValue f) ∧ AllHeights := by
  obtain ⟨hex,_,hh⟩ := colmez_conjecture avg
  exact ⟨hex,fun _ _ h => h.on_CMZero avg,hh⟩

end Colmez
