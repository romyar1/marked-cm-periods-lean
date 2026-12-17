import ColmezArithmetic.BostStages
import ColmezArithmetic.BostSeed
import ColmezArithmetic.BostControl

/-!
# Eliminating the auxiliary scale from the bound on the mean
-/

noncomputable section
namespace Colmez.ChosenBottom.Stage

open New New.Space NumberField SharedLean.CM Real Filter
open scoped Classical
open Scales Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}

/-- If there is any eligible stage, its finite conjugate bound supplies
the single fixed host. Otherwise the desired implication is empty. -/
theorem mean_of_unit_readings (a : ChosenBottom S ((ω.comp j).comp τ)) (U : Finset a.F) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
      (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock),
      letI : WeilData s.L := s.weil.some.data
      ∀ (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ),
      s.RankOne M B g σ₀ c U →
      (∀ z, IsIntegral ℤ (vacuumAt s.L (c σ₀) z)) → UnitReadings s.L (c σ₀) →
      |Arch.mean (fun σ => log ‖c σ‖)| ≤ B.n * (x : ℝ) ^ 30 := by
  by_cases hh : ∃ (y : ℕ) (t : a.Stage y), 1 ≤ y ∧
      letI : WeilData t.L := t.weil.some.data
      ∃ H : ℝ, Nonempty (Host t.L H)
  · obtain ⟨y,t,hy,H,⟨G⟩⟩ := hh
    let : WeilData t.L := t.weil.some.data
    obtain ⟨C,hC⟩ := bounded_from_host t hy t.weil.some.j_eq t.weil.some.integral G
    filter_upwards [hC,mean_of_bounded_scale a C U] with x h₁ h₂ s M B g σ₀ c h hi hp
    let : WeilData s.L := s.weil.some.data
    exact h₂ s M B g σ₀ c h hi hp (h₁ s)
  · filter_upwards [eventually_ge_atTop 1,decay_range U] with x hx hd s M B g σ₀ c h hi _
    let : WeilData s.L := s.weil.some.data
    exact (hh ⟨x,s,hx,h.host hd hi⟩).elim

end Colmez.ChosenBottom.Stage
