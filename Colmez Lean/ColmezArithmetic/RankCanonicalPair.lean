import ColmezArithmetic.RankDoubleIntegral
import ColmezArithmetic.RankDoubleTensor

/-!
# Interior and terminal comparison for the canonical evaluation

The finite evaluation in the coefficient theorem is the very same
translated projection used for the lattice and coset calculations.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw NumberField SharedLean.CM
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
    (σ₀ : B.L →+* ℂ) [Fact l.N.Prime]
    (i : Fin (m x/2))

local notation "A₀" => G.firstGrade i
local notation "B₁" => G.middleGrade i
local notation "r₀" => 2*i.val
local notation "r₁" => 2*i.val+1
local notation "r₂" => 2*i.val+2

local notation "ev" => G.splitEvaluation (G.finiteMap G.canonicalGeometry)

set_option maxHeartbeats 1200000 in
theorem eval_interior (h : r₂ ≤ m x - 1) : ev i.val = (G.interiorData i h).finEval := by
  rw [splitEvaluation, finiteMap, dite_eq_left i.isLt, G.transfer_interior i h]
  rfl

set_option maxHeartbeats 1200000 in
theorem eval_terminal (h : ¬ r₂ ≤ m x - 1) : ev i.val = (G.terminalData i h).finEval := by
  rw [splitEvaluation, finiteMap, dite_eq_left i.isLt, G.transfer_terminal i h]
  rfl

set_option maxHeartbeats 1600000 in
theorem canonical_middle : G.Middle M B g σ₀ (G.evaluated ev) := by
  apply G.middle_of_integrals
  intro i h
  exact G.integral_of_double_lift M B g σ₀ ev i (G.interiorData i h) (G.eval_interior i h)

set_option maxHeartbeats 1600000 in
theorem canonical_last : G.Last M B g σ₀ (G.evaluated ev) := by
  apply G.last_of_integrals
  intro i h
  exact G.integral_of_double_lift M B g σ₀ ev i (G.terminalData i h) (G.eval_terminal i h)

end Colmez.ChosenBottom.Stage.GradedRow
