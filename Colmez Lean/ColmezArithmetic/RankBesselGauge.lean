import ColmezArithmetic.RankBesselTests
import New.Spanning.Frames.RealPlaceGauge

/-!
# Real-place gauge for the marked shape

The exponent k − (3n + 6), the box radius and the lower bound on
the number of hyperbolic pairs all follow from the stage parameters.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical

namespace Colmez.ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (ha : ArchSize a.Q x)

include ha in
theorem real_place_sizes (hx' : 10^20 ≤ x) :
    Floors.RealPlaceSizes (s.initialShape hx)
      ((b a.Q x : ℝ) ^ (6 * (s.initialShape hx).n + 2))
      ((s.initialShape hx).k - (3 * (s.initialShape hx).n + 6)) (b a.Q x) := by
  obtain ⟨h₁,h₂,h₃⟩ := bessel_shape_room hx' (s.shape_n hx)
  have hk := s.shape_k hx
  have hr := s.shape_r hx
  have hb : 2 ≤ (b a.Q x : ℝ) := by exact_mod_cast (show 2 ≤ b a.Q x by
    have := ha.bessel_large
    omega)
  refine ⟨rfl,?_,by omega,by omega,by omega,?_,hb⟩
  · have h : 8 * R x ≤ b a.Q x := by
      refine le_trans ?_ ha.bessel_eight
      gcongr
      exact Nat.le_mul_of_pos_right _ (m_pos x)
    rw [hr]
    refine le_trans (by exact_mod_cast h : 8 * (R x : ℝ) ≤ b a.Q x) ?_
    exact le_self_pow₀ (by linarith) (by omega)
  · unfold Shape.n at h₃
    omega

end Colmez.ChosenBottom.Stage
