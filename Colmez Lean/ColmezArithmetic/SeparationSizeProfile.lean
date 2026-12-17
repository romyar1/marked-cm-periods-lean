import ColmezArithmetic.SeparationSizeHeight
import ColmezArithmetic.SeparationVacuumRate

/-!
# A common archimedean profile for all individual translates

The expansion charges the absolute sum of its scalar coefficients in
the stack. For an individual translate the coefficient has norm one.
The common Gaussian rate depends only on the stage index. The rank-one
log vacuum norm is the same on every edge. The expected Bost mean is
stated with the height of the actual stage chart.
-/

noncomputable section
open NumberField SharedLean.CM Real Filter
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))

theorem model_dimension : B.n = s.f := by
  have h : 2 * B.n = 2 * s.f := B.size.trans (New.finrank_eq_two_mul_card_infinitePlace s.L)
  omega

def primitiveProfile (u : (B.L →+* ℂ) → ℝ) : s.Profile M B where
  rate _ := Vacuum.stageRate x
  cost _ := 0
  vacuum _ := u

/-- The Bost identity in the metric with the factor (2π)^(-f). -/
def BostMean (u : (B.L →+* ℂ) → ℝ) : Prop :=
  Arch.mean u = B.C.height / 2 + s.f / 4 * log (2 * π)

/-- The exact degree formula or the polynomial estimate used by the determinant. -/
def MeanControl (x n : ℕ) (m h : ℝ) : Prop :=
  -m = -(h / 2 + n / 4 * log (2 * π)) ∨ |m| ≤ n * (x : ℝ) ^ 30

def ControlledMean (u : (B.L →+* ℂ) → ℝ) : Prop :=
  MeanControl x B.n (Arch.mean u) B.C.height

variable [IsGalois ℚ K] [IsCMField E] {P : AbsolutePeriod} (A : CMModel (ω.comp j) S)

theorem primitive_mean (ha : A.Symbols (periodOn P j)) (hb : B.Symbols (periodOn P M.ι))
    {u : (B.L →+* ℂ) → ℝ} (hu : s.BostMean M B u) :
    Arch.mean u = s.f * (A.C.height / A.n / 2 + log (2 * π) / 4) := by
  rw [BostMean] at hu
  rw [hu, M.height_per_dimension B A ha hb, s.model_dimension M B]
  ring

omit [IsGalois ℚ K] [IsCMField E] in
/-- Uniformity in all choices of stage, splitting field and model.
Either alternative of the bound on the vacuum mean suffices. -/
theorem primitiveSmallOfHeight (D : Budget a) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
      (B : CMModel (ω.comp M.ι) (s.field.induce S)) (u : (B.L →+* ℂ) → ℝ),
      B.C.height = B.n * (A.C.height / A.n) → s.ControlledMean M B u → (s.primitiveProfile M B u).Small D := by
  filter_upwards [archSize a.Q_pos, Vacuum.stageRate_budget D, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop |A.C.height / A.n / 2 + log (2 * π) / 4|)]
    with x h hr hA s M B u hb hu
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => hr⟩
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change |Arch.mean u| ≤ _
    rcases hu with he | hbound
    · have hu : s.BostMean M B u := by
        rw [BostMean,← s.model_dimension M B]
        exact neg_inj.mp he
      have hey : Arch.mean u = s.f * (A.C.height / A.n / 2 + log (2 * π) / 4) := by
        rw [BostMean] at hu
        rw [hu,hb,s.model_dimension M B]
        ring
      rw [hey, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hA.trans (h.budget_one (by have := D.large; omega)))
        (Nat.cast_nonneg _)
    · rw [s.model_dimension M B] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h.pos_real (by have := D.large; omega)) (Nat.cast_nonneg _))

theorem primitiveSmall (D : Budget a) (ha : A.Symbols (periodOn P j)) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
      (B : CMModel (ω.comp M.ι) (s.field.induce S)) (u : (B.L →+* ℂ) → ℝ),
      B.Symbols (periodOn P M.ι) → s.ControlledMean M B u → (s.primitiveProfile M B u).Small D := by
  filter_upwards [primitiveSmallOfHeight A D] with x hh s M B u hb hu
  exact hh s M B u (M.height_per_dimension B A ha hb) hu

theorem primitiveEdges (D : Budget a) (ha : A.Symbols (periodOn P j)) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels)
      (M : MarkedSplitting ω j τ s.field) (B : CMModel (ω.comp M.ι) (s.field.induce S))
      (g : B.Fock) (u : (B.L →+* ℂ) → ℝ),
      B.Symbols (periodOn P M.ι) → s.ControlledMean M B u →
      s.SmallEdges hx l M B g A D (s.primitiveProfile M B u) := by
  filter_upwards [primitiveSmall A D ha, smallEdges A D (by have := D.large; omega)]
    with x h₁ h₂ s hx l M B g u hb hu
  exact h₂ s hx l M B g _ (h₁ s M B u hb hu)

end Colmez.ChosenBottom.Stage
