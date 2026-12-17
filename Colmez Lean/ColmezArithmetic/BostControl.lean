import ColmezArithmetic.BostProfile

/-!
# A fixed exponent for the mean logarithmic vacuum norm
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
theorem mean_of_bounded_scale (a : ChosenBottom S ((ω.comp j).comp τ))
    (C : ℝ) (U : Finset a.F) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
      (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock) [_W : WeilData s.L]
      (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ),
      s.RankOne M B g σ₀ c U →
      (∀ z, IsIntegral ℤ (vacuumAt s.L (c σ₀) z)) → UnitReadings s.L (c σ₀) →
      BoundedScale s.L (C * (q a.Q x : ℝ) ^ 2) →
      |Arch.mean (fun σ => log ‖c σ‖)| ≤ B.n * (x : ℝ) ^ 30 := by
  let D₀ : Budget a := {
    n := 61
    large := le_rfl
    c := fun _ => 0
    fixed := fun _ _ => le_rfl
    C := max 80 (max (6 + fixedConstant a.Q.primeFactors (fun _ => 0))
      (Fintype.card (InfinitePlace a.F) * (a.Q : ℝ)))
    minimum := le_max_left _ _
    loss := (le_max_left _ _).trans (le_max_right _ _)
    degree := (le_max_right _ _).trans (le_max_right _ _) }
  filter_upwards [small_of_bounded_scale a D₀ C U] with x he s M B g W σ₀ c h hi hp hb
  rw [s.model_dimension M B]
  have hh := (he s M B g σ₀ c h hi hp hb).normalization 0 (m_pos x)
  have hn : D₀.n / 2 = 30 := by change (61 : ℕ) / 2 = 30; decide
  rw [hn] at hh
  exact hh

end Colmez.ChosenBottom.Stage
