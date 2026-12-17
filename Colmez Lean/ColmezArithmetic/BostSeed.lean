import ColmezArithmetic.BostBounds
import ColmezArithmetic.BostHost

/-!
# A fixed host from any one integral marked stage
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
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {c : (B.L →+* ℂ) → ℂ} {D : Finset a.F}

theorem RankOne.bounded_scale (h : s.RankOne M B g σ₀ c D)
    (hd : DecayRange a D x) (hi : ∀ z, IsIntegral ℤ (vacuumAt s.L (c σ₀) z)) :
    ∃ H : ℝ, BoundedScale s.L H := by
  let f := fun σ => log ‖c σ‖
  have hn : (Finset.univ : Finset (B.L →+* ℂ)).Nonempty := ⟨σ₀,Finset.mem_univ _⟩
  refine ⟨Finset.univ.sup' hn f + Arch.packing s.f (stageRate x) / 2, c σ₀,
    h.primitive σ₀,fun p _ _ z => norm_le_one_of_isIntegral ιₚ (hi z),?_⟩
  intro ρ z
  by_cases hz : vacuumAt s.L (c σ₀) z = 0
  · rw [hz,map_zero,norm_zero]
    exact (exp_pos _).le
  apply (log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero ρ).mpr hz))).mp
  exact (h.conjugate_log hd ρ z hz).trans
    (add_le_add_left (Finset.le_sup' f (Finset.mem_univ _)) _)

theorem RankOne.host (h : s.RankOne M B g σ₀ c D)
    (hd : DecayRange a D x) (hi : ∀ z, IsIntegral ℤ (vacuumAt s.L (c σ₀) z)) :
    ∃ H : ℝ, Nonempty (Host s.L H) := by
  obtain ⟨H,hH⟩ := h.bounded_scale hd hi
  exact ⟨H,host_of_scale hH⟩

end Colmez.ChosenBottom.Stage
