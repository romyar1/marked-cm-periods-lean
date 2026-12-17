import ColmezArithmetic.RankRowBranch
import ColmezArithmetic.RankStageTensor
import ColmezArithmetic.RankBranchRestriction

/-!
# The terminal form obtained by branching the upper lift

The block covariance of the selected integral matrix makes its pointwise
restriction a smooth algebraic form. Its automorphic realization supplies
the final test vector. Reading that vector back in the upper row order
recovers the unscaled integral matrix at the embedded point.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc) (ha : ArchSize a.Q x)

theorem final_intertwines :
    IntertwinesBlock G.finalBlock (s.diagram hx).twist (s.diagram hx).twist G.finalBranch := by
  apply rename_intertwines
  intro g y hy
  have he := s.covariance hx l hc ℂ g 1 y hy
  simpa using he


def restrictForm : s.UpperForm hx →ₗ[ℂ] (s.triangle G.Y).Forms 0 (G.analytic.len + 1) :=
  letI := G.terminal_std
  ((G.analytic.space (G.analytic.len+1)).toAlgForm (G.final_parameter ha)).symm.toLinearMap.comp
    (restrictBlock G.final_intertwines)

theorem restrict_value (ψ : s.UpperForm hx) (g : Gf s.L (G.analytic.Y (G.analytic.len + 1))) :
    letI := G.terminal_std
    ((G.analytic.space (G.analytic.len+1)).toAlgForm (G.final_parameter ha)
        (G.restrictForm ha ψ)).val g =
      G.finalBranch *ᵥ ψ.val (border G.finalBlock g) := by
  let := G.terminal_std
  let e := (G.analytic.space (G.analytic.len + 1)).toAlgForm (G.final_parameter ha)
  exact congrArg (fun w ↦ w.val g) (e.apply_symm_apply (restrictBlock G.final_intertwines ψ))

set_option maxHeartbeats 1100000 in
theorem restricted_read (ψ : s.UpperForm hx) (p : s.Points) :
    G.terminalMap ha (G.restrictForm ha ψ) p =
      (s.branch hx l hc).B.map (Int.cast : ℤ → ℂ) *ᵥ ψ.val (s.embedLast hx p) := by
  obtain ⟨g,rfl⟩ := (renamePoint G.finalRows).surjective p
  have hpoint : border G.finalBlock g = s.embedLast hx (renamePoint G.finalRows g) :=
    block_point G.finalRows (s.lastRow hx) G.block_signs g
  rw [G.terminal_read ha, G.restrict_value ha, hpoint, finalBranch, ← mulVec_mulVec]
  exact rename_leftInverse (s.diagram hx).output G.finalRows.symm _

end Colmez.ChosenBottom.Stage.GradedRow
