import ColmezArithmetic.RankTripleMap

/-!
# Both marked group actions from one triple Weil identity

The split translation uses only the last component of the triple,
and the integrated-level action uses all three. At the last pair
the upper component beyond the graded row is the identity.
-/
noncomputable section
open New New.Exchange New.Seesaw New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ)
    (F : G.JointMap) (hF : G.PreservesFinite F) (he : G.Intertwines F)

include hF he

set_option maxHeartbeats 1200000 in
theorem joint_level : G.LevelEquivariant M B g σ₀ (G.splitEvaluation F) := by
  intro b hb j hj Φ Ψ
  refine G.intertwined F M B g σ₀ hF he j hj (b (2*j)).val (b (2*j+1)).val
    (b (2*j+2)).val ?_ Φ Ψ
  intro hr
  rw [hb _ (by rw [(s.grid hx).1,hr])]; rfl

set_option maxHeartbeats 1400000 in
theorem joint_split : G.EvaluationEquivariant M B g σ₀ (G.splitEvaluation F) := by
  intro j hj w _ Φ Ψ
  have hj' : 2*j+2 ≤ m x - 1 := hj
  have h' := G.intertwined F M B g σ₀ hF he j (by omega) 1 1
    (s.upperUnit hx l hc (2*j+2) w) (by omega) Φ Ψ
  unfold upperUnit at h'
  rw [G.inclAt_one, G.inclAt_one, G.inclAt_unit (2*j+2) hj] at h'
  simp only [Prod.mk_one_one,map_one,one_apply_eq_self] at h'
  exact h'

end Colmez.ChosenBottom.Stage.GradedRow
