import ColmezArithmetic.PeriodCharacter
import ColmezArithmetic.IntrinsicComparison

/-!
# The period functional as interpolation of measured geometric periods

The condition uses the actual real logarithms of the marked periods.
It can equivalently be imposed by the two symbol identities in primitive
charts. The normalized values determine the functional on every
balanced class function before using a mean formula.
-/
noncomputable section
open NumberField SharedLean.CM New
open scoped Classical Real
namespace Colmez

def GeometricPeriod (ω : Qbar →ₐ[ℚ] ℂ) (P : AbsolutePeriod) : Prop :=
  P 1 = (Real.log (2 * π) : ℂ) ∧
  ∀ {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] (j : K →ₐ[ℚ] Qbar) (S : EmbeddingType E) (τ : E →ₐ[ℚ] K),
    (ω.comp j).comp τ ∈ S.val →
      periodOn P j (marked (splitType (ω.comp j) S) τ) = markedPeriod S ((ω.comp j).comp τ)

variable {ω : Qbar →ₐ[ℚ] ℂ} {P Q : AbsolutePeriod}

theorem GeometricPeriod.ratios (h : GeometricPeriod ω P) : CompatibleRatios ω P := by
  intro K _ _ _ E _ _ _ j S A ha b _ i
  have hs : b.Symbol (periodOn P j) i 1 1 :=
    (b.symbol_markedLog i _ _ _).mpr ((h.2 j S _ (A.mark i)).trans (markedPeriod_eq_log A ha b i))
  exact ⟨1,1,hs,b.opposite_of_normalized i (P := periodOn P j) h.1 hs⟩

theorem CompatibleRatios.geometric (h : CompatibleRatios ω P) : GeometricPeriod ω P := by
  refine ⟨?_,?_⟩
  · obtain ⟨D⟩ := host_parameters ℚ
    exact (h.represents (IsAlgClosed.lift : galoisClosureC D.F →ₐ[ℚ] Qbar)).1
  intro E K _ _ _ _ _ _ j S τ ht
  obtain ⟨A,_,ha⟩ := compatible_models E K (ω.comp j) S τ
  have hx : τ ∈ Set.range A.τ := by rw [A.covers]; exact ht
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨b,x,y,hs⟩ := h.symbols A ha i
  exact ((b.symbol_markedLog i _ x y).mp hs).trans (markedPeriod_eq_log A ha b i).symm

theorem geometricPeriod_iff : GeometricPeriod ω P ↔ CompatibleRatios ω P :=
  ⟨GeometricPeriod.ratios,CompatibleRatios.geometric⟩

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

theorem GeometricPeriod.unique (h : GeometricPeriod ω P) (h' : GeometricPeriod ω Q)
    (j : K →ₐ[ℚ] Qbar) {u : (K ≃ₐ[ℚ] K) → ℂ} (hc : IsClass u) (hb : (conjugation K).Balanced u) :
    periodOn P j u = periodOn Q j u :=
  (CompatibleRatios.represents h.ratios j).unique (CompatibleRatios.represents h'.ratios j) hc hb

theorem GeometricPeriod.formula (h : GeometricPeriod ω P) (j : K →ₐ[ℚ] Qbar)
    (hm : MeanUpperBound K) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) :=
  (finite_period_theorem (ω.comp j) hm).2 _ (CompatibleRatios.represents h.ratios j)

end Colmez
