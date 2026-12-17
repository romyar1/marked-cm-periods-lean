import ColmezArithmetic.RationalCM
import ColmezArithmetic.ColmezTheorem

/-!
# Colmez's rational-linear functional and complex scalar extension

A real-valued rational-linear functional on CM⁰ is specified by the
Tate class and the measured marked periods. Every complex-linear
extension is a period functional in the two-order formulation, and
conversely that formulation recovers the unique rational functional.
-/
noncomputable section
open SharedLean.CM SharedLean.ScalarRelations NumberField Submodule
open scoped Classical Real
namespace Colmez

abbrev RationalHeight := CMZero →ₗ[ℚ] ℝ

def ComplexExtension (h : RationalHeight) (P : AbsolutePeriod) : Prop :=
  ∀ f : CMZero, P (castValues ℚ ℂ f.val) = (h f : ℂ)

def IsColmezHeight (ω : Qbar →ₐ[ℚ] ℂ) (h : RationalHeight) : Prop :=
  h tateClass = Real.log (2 * π) ∧
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    (j : K →ₐ[ℚ] Qbar) (T : EmbeddingType K), ω.comp j ∈ T.val →
    (h (cmMark j (ω.comp j) T) : ℂ) = markedPeriod T (ω.comp j)

def realPart (P : AbsolutePeriod) : RationalHeight :=
  (Complex.reCLM.toLinearMap.restrictScalars ℚ).comp
    ((P.restrictScalars ℚ).comp ((castValues ℚ ℂ).comp CMZero.subtype))

variable {ω : Qbar →ₐ[ℚ] ℂ} {P Q : AbsolutePeriod} {h k : RationalHeight}

theorem exists_complexExtension (h : RationalHeight) : ∃ P, ComplexExtension h P :=
  extend_subspace (((Algebra.linearMap ℝ ℂ).restrictScalars ℚ).comp h)

theorem ComplexExtension.colmez_iff (he : ComplexExtension h P) :
    ColmezPeriod ω P ↔ IsColmezHeight ω h := by
  have ht : P 1 = (h tateClass : ℂ) := by rw [← tateClass_cast,he]
  have hm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
      (j : K →ₐ[ℚ] Qbar) (T : EmbeddingType K) :
      periodOn P j (markedAt (ω.comp j) T) = (h (cmMark j (ω.comp j) T) : ℂ) := by
    rw [← he]
    change P (pullAlong j _) = P (castValues ℚ ℂ (rationalAt j (ω.comp j) T))
    rw [rationalAt_cast]
  constructor
  · intro hp
    have hg := geometricPeriod_iff_colmezPeriod.mpr hp
    refine ⟨Complex.ofReal_injective (ht.symm.trans hg.1),?_⟩
    intro K _ _ _ _ j T hs
    rw [← hm]
    exact (periodIdentities_iff.mp (hp j)).2 T hs
  · intro hh K _ _ _ _ j
    refine periodIdentities_iff.mpr ⟨ht.trans (congrArg Complex.ofReal hh.1),?_⟩
    exact fun T hs => (hm j T).trans (hh.2 j T hs)

theorem ColmezPeriod.real (hp : ColmezPeriod ω P) : IsColmezHeight ω (realPart P) := by
  have hg := geometricPeriod_iff_colmezPeriod.mpr hp
  refine ⟨?_,?_⟩
  · change (P (castValues ℚ ℂ tateClass.val)).re = _
    rw [tateClass_cast,hg.1,Complex.ofReal_re]
  intro K _ _ _ _ j T ht
  change ((P (castValues ℚ ℂ (rationalAt j (ω.comp j) T))).re : ℂ) = _
  rw [rationalAt_cast]
  change ((periodOn P j (markedAt (ω.comp j) T)).re : ℂ) = _
  rw [(periodIdentities_iff.mp (hp j)).2 T ht]
  rfl

theorem ColmezPeriod.eq_on_CMZero (hp : ColmezPeriod ω P) (hq : ColmezPeriod ω Q) (f : CMZero) :
    P (castValues ℚ ℂ f.val) = Q (castValues ℚ ℂ f.val) := by
  let d := ((P - Q).restrictScalars ℚ).comp (castValues (X := AbsoluteAut) ℚ ℂ)
  have hle : CMZero ≤ LinearMap.ker d := by
    rw [cmZero_span ω]
    apply span_le.mpr
    intro u hu
    change P (castValues ℚ ℂ u) - Q (castValues ℚ ℂ u) = 0
    apply sub_eq_zero.mpr
    rcases hu with rfl | ⟨K,_,_,_,_,j,T,ht,rfl⟩
    · have e : castValues ℚ ℂ (1 : RationalClass) = 1 := tateClass_cast
      rw [e,(geometricPeriod_iff_colmezPeriod.mpr hp).1,(geometricPeriod_iff_colmezPeriod.mpr hq).1]
    rw [rationalAt_cast]
    exact ((periodIdentities_iff.mp (hp j)).2 T ht).trans
      ((periodIdentities_iff.mp (hq j)).2 T ht).symm
  exact sub_eq_zero.mp (show d f.val = 0 from hle f.property)

theorem IsColmezHeight.unique (hh : IsColmezHeight ω h) (hk : IsColmezHeight ω k) : h = k := by
  obtain ⟨P,hP⟩ := exists_complexExtension h
  obtain ⟨Q,hQ⟩ := exists_complexExtension k
  have e := ColmezPeriod.eq_on_CMZero (hP.colmez_iff.mpr hh) (hQ.colmez_iff.mpr hk)
  apply LinearMap.ext
  intro f
  exact Complex.ofReal_injective ((hP f).symm.trans ((e f).trans (hQ f)))

end Colmez
