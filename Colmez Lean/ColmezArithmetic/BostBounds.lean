import ColmezArithmetic.BostScalar
import ColmezArithmetic.SeparationVacuumStage
import ColmezArithmetic.SeparationSizeProfile

/-!
# Two-sided estimates for the mean of the actual transported norm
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

namespace RankOne
variable (h : s.RankOne M B g σ₀ c D)
include h

theorem mean_upper {H : ℝ} (hu : UnitReadings s.L (c σ₀)) (hb : BoundedScale s.L H) :
    Arch.mean (fun σ => log ‖c σ‖) ≤ H := by
  obtain ⟨r,hr,hr₀,hb'⟩ := integral_ratio s.L (h.primitive σ₀) hu hb
  apply Arch.mean_le_of_integral σ₀ _ hr hr₀
  intro ρ
  obtain ⟨T,_,u,hu',hg⟩ := h.conjugate ρ
  have hu₀ : u ≠ 0 := by
    rw [← norm_ne_zero_iff,hu']
    exact norm_ne_zero_iff.mpr (h.primitive _)
  have hb₁ := hg.log_bound hr₀ hu₀ (hb' ρ)
  rw [hu'] at hb₁
  exact hb₁

theorem conjugate_log (hD : DecayRange a D x) (ρ : ℂ ≃+* ℂ) (z : Unit → 𝔸f s.L)
    (hz : vacuumAt s.L (c σ₀) z ≠ 0) :
    log ‖ρ (vacuumAt s.L (c σ₀) z)‖ ≤ log ‖c (ρ.toRingHom.comp σ₀)‖ +
      Arch.packing s.f (stageRate x) / 2 := by
  obtain ⟨T,ht,u,hu,hg⟩ := h.conjugate ρ
  let _ := T.weil s.units_for_tate
  have hu₀ : u ≠ 0 := by
    rw [← norm_ne_zero_iff,hu]
    exact norm_ne_zero_iff.mpr (h.primitive _)
  apply (log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero ρ).mpr hz))).mpr
  have hnorm : ‖u‖ = ‖c (ρ.toRingHom.comp σ₀)‖ := hu
  rw [hg.value z,← hnorm]
  have he : s.f = Fintype.card (InfinitePlace (Fibre s.L ρ)) := Fintype.card_congr (places s.L ρ)
  rw [he]
  exact vacuumAt_le (Fibre s.L ρ) (stageRate_pos x)
    (s.conjugate_decay D T h.skew ht hD) hu₀ z

theorem mean_lower (hD : DecayRange a D x)
    (hi : ∀ z, IsIntegral ℤ (vacuumAt s.L (c σ₀) z)) :
    -(Arch.packing s.f (stageRate x) / 2) ≤ Arch.mean (fun σ => log ‖c σ‖) := by
  obtain ⟨z,hz⟩ := exists_vacuumAt_ne s.L (h.primitive σ₀)
  have he := Arch.mean_le_of_integral σ₀ (fun σ => -log ‖c σ‖) (hi z) hz
    (H := Arch.packing s.f (stageRate x) / 2) (fun ρ => by
      rw [← sub_eq_add_neg,sub_le_iff_le_add']
      exact h.conjugate_log hD ρ z hz)
  rw [Arch.mean,Finset.sum_neg_distrib,neg_div] at he
  exact neg_le.mp he

end RankOne

end Colmez.ChosenBottom.Stage
