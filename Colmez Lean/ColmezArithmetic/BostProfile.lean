import ColmezArithmetic.BostBounds
import ColmezArithmetic.BostGrowth

/-!
# The stage estimates from primitivity and a bounded auxiliary normalization
-/

noncomputable section
namespace Colmez.ChosenBottom.Stage

open New New.Space NumberField SharedLean.CM Real Filter
open scoped Classical
open Scales Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [_W : WeilData s.L] {σ₀ : B.L →+* ℂ} {c : (B.L →+* ℂ) → ℂ} {D : Finset a.F}

/-- A two-sided bound on the mean suffices for the archimedean estimates. The auxiliary scale may vary with the stage. -/
theorem small_of_bounded_scale (a : ChosenBottom S ((ω.comp j).comp τ))
    (D₀ : Budget a) (C : ℝ) (U : Finset a.F) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
      (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock) [_W : WeilData s.L]
      (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ),
      s.RankOne M B g σ₀ c U →
      (∀ z, IsIntegral ℤ (vacuumAt s.L (c σ₀) z)) → UnitReadings s.L (c σ₀) →
      BoundedScale s.L (C * (q a.Q x : ℝ) ^ 2) →
      (s.primitiveProfile M B (fun σ => log ‖c σ‖)).Small D₀ := by
  filter_upwards [decay_range U,quadratic_allowance D₀ C,packing_allowance D₀,
    stageRate_budget D₀] with x hd hu hl hr s M B g W σ₀ c h hi hp hb
  refine ⟨fun _ _ => ?_,fun _ _ => ?_,fun _ _ => hr⟩
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change |Arch.mean (fun σ => log ‖c σ‖)| ≤ _
    exact abs_le.mpr ⟨(neg_le_neg (hl s)).trans (h.mean_lower hd hi),
      (h.mean_upper hp hb).trans (hu s)⟩

end Colmez.ChosenBottom.Stage
