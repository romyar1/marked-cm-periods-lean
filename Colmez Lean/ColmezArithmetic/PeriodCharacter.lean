import ColmezArithmetic.PaperFormulas
import ColmezArithmetic.MeasuredPeriod
import ColmezArithmetic.PeriodUniqueness
import ColmezArithmetic.CanonicalMeanBound

/-!
# Periods on a fixed quotient determined by their geometric values

A finite Galois CM field and one complex embedding suffice to describe
the period functional on its balanced class functions. Only the marks
of that field through the given embedding and the Tate value are used
in the uniqueness statement.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    {η : K →ₐ[ℚ] ℂ} {ξ : L →ₐ[ℚ] ℂ} {S : EmbeddingType E}

variable [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)

def RepresentsPeriods (η : K →ₐ[ℚ] ℂ) (P : Functional G) : Prop :=
  P 1 = (Real.log (2 * π) : ℂ) ∧
    ∀ T : EmbeddingType K, η ∈ T.val → P (markedAt η T) = markedPeriod T η

theorem RepresentsPeriods.unique {P Q : Functional G}
    (hP : RepresentsPeriods η P) (hQ : RepresentsPeriods η Q)
    {u : G → ℂ} (hc : IsClass u) (hb : (conjugation K).Balanced u) : P u = Q u :=
  agree_at_types η (hP.1.trans hQ.1.symm) (fun T ht => (hP.2 T ht).trans (hQ.2 T ht).symm) hc hb

theorem CompatibleRatios.represents {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod}
    (hp : CompatibleRatios ω P) (j : K →ₐ[ℚ] Qbar) : RepresentsPeriods (ω.comp j) (periodOn P j) := by
  refine ⟨?_,?_⟩
  · have h := hp.unit compatible_models j
    change artinZ K 0 1 - P 1 = 0 at h
    rw [artinZ_trivial,trivial_log_derivative] at h
    exact (sub_eq_zero.mp h).symm
  intro T ht
  obtain ⟨A,_,ha⟩ := compatible_models K K (ω.comp j) T (AlgHom.id ℚ K)
  have hm : AlgHom.id ℚ K ∈ Set.range A.τ := by rw [A.covers]; exact ht
  obtain ⟨i,hi⟩ := hm
  obtain ⟨b,x,y,hs⟩ := hp.symbols A ha i
  rw [b.symbol_markedLog] at hs
  rw [← markedPeriod_eq_log A ha b i,hi] at hs
  rw [markedAt_split]
  exact hs

theorem artin_at_mark (η : K →ₐ[ℚ] ℂ) (τ : E →ₐ[ℚ] K) (ht : η.comp τ ∈ S.val)
    (hm : MeanFormula K) :
    artinZ K 0 (dual (marked (splitType η S) τ)) = markedPeriod S (η.comp τ) := by
  obtain ⟨A,_,ha⟩ := compatible_models E K η S τ
  have hx : τ ∈ Set.range A.τ := by rw [A.covers]; exact ht
  obtain ⟨i,rfl⟩ := hx
  have he := ComponentPositive.error_zero (component_positive IsAlgClosed.lift)
    compatible_models hm A ha i
  rw [markedPeriod_error A ha,sub_eq_zero] at he
  exact he

theorem represents_analytic (η : K →ₐ[ℚ] ℂ) (hm : MeanFormula K) :
    RepresentsPeriods η ((artinZ K 0).comp dual) := by
  refine ⟨?_,?_⟩
  · change artinZ K 0 1 = _
    rw [artinZ_trivial,trivial_log_derivative]
  intro T ht
  rw [markedAt_split]
  exact artin_at_mark η (AlgHom.id ℚ K) (S := T) ht hm

theorem finite_period_theorem (η : K →ₐ[ℚ] ℂ) (hm : MeanUpperBound K) :
    (∃ P : Functional G, RepresentsPeriods η P) ∧
      ∀ P : Functional G, RepresentsPeriods η P →
        ∀ u : G → ℂ, IsClass u → (conjugation K).Balanced u → P u = artinZ K 0 (dual u) := by
  have h := represents_analytic η ((meanFormula_iff_upperBound K).mpr hm)
  exact ⟨⟨_,h⟩,fun _ hP _ hc hb => hP.unique h hc hb⟩

end Colmez
