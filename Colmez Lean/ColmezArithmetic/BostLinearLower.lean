import ColmezArithmetic.BostBounds
import ColmezArithmetic.BostPrimitive
import ColmezArithmetic.SeparationWeilRankOne

/-!
# A linear lower bound on the mean vacuum norm

Fix the Gaussian rate once using the finite set of conjugate bottom
factors. It works on every stage. A single nonzero integral value and
the product formula then give the lower estimate without a degree formula.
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

theorem conjugate_decay_fixed {y : ℕ} {ρ : ℂ ≃+* ℂ} (T : Tate s.L ρ)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (ht : ∃ t ∈ D, T.t = algebraMap a.F s.L t) (hD : DecayRange a D y) :
    let W' := T.weil s.units_for_tate
    ∀ w : InfinitePlace (Fibre s.L ρ), stageRate y ≤ π * (Φ w W'.j).im := by
  obtain ⟨t,ht,he⟩ := ht
  intro W' w
  let f : s.L →+* ℂ := @New.Φ (Fibre s.L ρ) _ _ w
  have hi : (f.comp (algebraMap a.F s.L)) (-1 / (a.imaginary : a.F) / t) = Φ w W'.j := by
    change f (algebraMap a.F s.L (-1 / (a.imaginary : a.F) / t)) = f (W.j / T.t)
    simp only [map_div₀, map_neg, map_one, hj, he]
  rw [← hi]
  exact hD t ht _ (by rw [hi]; exact W'.im_pos w)


theorem fixed_packing_bound (y : ℕ) {d : ℕ} (hd : 0 < d) :
    Arch.packing d (stageRate y) / 2 ≤ d * (3 / 2 * log ((y : ℝ) + 2)) := by
  have hf : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht := (neg_le_abs _).trans_eq (stageRate_cost y)
  have hl : 0 ≤ log ((y : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y])
  rw [Arch.packing_linear]
  calc
    _ ≤ (2 * (d : ℝ) + 1) * log ((y : ℝ) + 2) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hf hl]

namespace RankOne
variable (h : s.RankOne M B g σ₀ c D)
include h

theorem conjugate_log_fixed {y : ℕ} (hD : DecayRange a D y) (ρ : ℂ ≃+* ℂ) (z : Unit → 𝔸f s.L)
    (hz : vacuumAt s.L (c σ₀) z ≠ 0) :
    log ‖ρ (vacuumAt s.L (c σ₀) z)‖ ≤ log ‖c (ρ.toRingHom.comp σ₀)‖ +
      Arch.packing s.f (stageRate y) / 2 := by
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
  exact vacuumAt_le (Fibre s.L ρ) (stageRate_pos y)
    (conjugate_decay_fixed (s := s) T h.skew ht hD) hu₀ z

theorem mean_lower_fixed {y : ℕ} (hD : DecayRange a D y)
    (hi : ∀ z, IsIntegral ℤ (vacuumAt s.L (c σ₀) z)) :
    -(Arch.packing s.f (stageRate y) / 2) ≤ Arch.mean (fun σ => log ‖c σ‖) := by
  obtain ⟨z,hz⟩ := exists_vacuumAt_ne s.L (h.primitive σ₀)
  have he := Arch.mean_le_of_integral σ₀ (fun σ => -log ‖c σ‖) (hi z) hz
    (H := Arch.packing s.f (stageRate y) / 2) (fun ρ => by
      rw [← sub_eq_add_neg,sub_le_iff_le_add']
      exact h.conjugate_log_fixed hD ρ z hz)
  rw [Arch.mean,Finset.sum_neg_distrib,neg_div] at he
  exact neg_le.mp he


theorem mean_linear_lower {y : ℕ} (hD : DecayRange a D y)
    (hi : ∀ z, IsIntegral ℤ (vacuumAt s.L (c σ₀) z)) :
    -(s.f * (3 / 2 * log ((y : ℝ) + 2))) ≤ Arch.mean (fun σ => log ‖c σ‖) := by
  refine le_trans (neg_le_neg ?_) (h.mean_lower_fixed hD hi)
  exact fixed_packing_bound y (Fintype.card_pos (α := InfinitePlace s.L))

end RankOne

/-- A single constant works for every stage, model and rigid frame over
this bottom datum. The right side is the logarithmic Haar norm mean. -/
theorem PrincipalFrames.uniform_mean_lower (a : ChosenBottom S ((ω.comp j).comp τ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℕ} (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
      (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock) [W : WeilData s.L]
      (σ₀ : B.L →+* ℂ) (h : B.Eigenchart) (P : s.PrincipalFrames M B g σ₀ h),
      W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F) → P.RigidOpen →
      -(s.f * C) ≤ Arch.mean P.basisNorm := by
  obtain ⟨U,hU⟩ := BottomFactor.finite_minimal a.F
  obtain ⟨y,hy⟩ := (decay_range (a := a) U).exists
  refine ⟨3 / 2 * log ((y : ℝ) + 2),mul_nonneg (by norm_num)
      (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y])),?_⟩
  intro x s M B g W σ₀ h P hj hP
  rw [show P.basisNorm = fun σ => log ‖P.coefficient σ‖ from funext P.basisNorm_eq]
  exact (P.rankOne hU hj).mean_linear_lower hy (P.primitive_readings hP).1

end Colmez.ChosenBottom.Stage
