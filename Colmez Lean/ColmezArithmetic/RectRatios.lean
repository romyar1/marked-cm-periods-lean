import ColmezArithmetic.RectVanishing
import ColmezArithmetic.CanonicalRatios
import ColmezArithmetic.HostTheorem

/-!
# The analytic period formula and the geometric comparison

For a functional satisfying the analytic formula, the error in the
single-pair comparison is twice the marked component error. This holds
for every choice of both algebraic multipliers. The value at the constant
function supplies the reverse comparison.
-/

noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez

def ComponentsZero (ω : Qbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] [IsCMField K] (j : K →ₐ[ℚ] Qbar) {S : EmbeddingType E}
    (A : CMModel (ω.comp j) S), A.Compatible → ∀ i : Fin A.n, A.componentError i = 0

variable {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod}

theorem ComponentPositive.components_zero (h : ComponentPositive ω) (models : CompatibleModels)
    (mean : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K], MeanFormula K) :
    ComponentsZero ω := by
  intro E K _ _ _ _ _ _ _ j S A hA
  exact h.zero_of_mean j models (mean K) A hA

set_option maxHeartbeats 1400000 in
theorem CMModel.Betti.symbol_iff_error_zero {E K : Type} [Field E] [NumberField E]
    [IsCMField E] [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {A : CMModel (ω.comp j) S}
    (b : A.Betti) (hp : PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0))
    (i : Fin A.n) (x y : A.Lˣ) :
    b.Symbol (periodOn P j) i x y ↔ A.componentError i = 0 := by
  obtain ⟨T,he⟩ := EvaluationTower.realize_mark ω j S (A.τ i)
  have hb := (conjugation K).marked_pair T 1
  rw [he] at hb
  have hd := congrArg Complex.ofReal (b.degree i)
  push_cast at hd
  rw [b.symbol_conductor,hp (marked (splitType (ω.comp j) S) (A.τ i)) (av_class _) ⟨1,hb⟩]
  unfold CMModel.componentError CMModel.contribution
  constructor
  · intro hs
    linear_combination (hs + hd) / 2
  · intro hs
    linear_combination 2 * hs - hd

theorem AllPeriods.compatible_ratios (hp : AllPeriods P)
    (hn : P 1 = (Real.log (2 * π) : ℂ)) (hz : ComponentsZero ω) :
    CMCompatibleRatios ω P := by
  intro K _ _ _ _ E _ _ _ j S A hA b _ i
  have hf := (b.symbol_iff_error_zero (hp K j) i 1 1).mpr (hz j A hA i)
  exact ⟨1,1,hf,b.opposite_of_normalized i hn hf⟩

theorem CMCompatibleRatios.errors_zero (hr : CMCompatibleRatios ω P)
    (hp : AllPeriods P) : ComponentsZero ω := by
  intro E K _ _ _ _ _ _ _ j S A hA i
  obtain ⟨b,hb⟩ := A.exists_rational_betti hA.1
  obtain ⟨x,y,hs,_⟩ := hr j A hA b hb i
  exact (b.symbol_iff_error_zero (hp K j) i x y).mp hs

end Colmez
