import ColmezArithmetic.RankBranchTransport
import ColmezArithmetic.RankRowRead

/-!
# The stage branching law in the terminal pairing

Use the very same integral matrix as in the upper-column formula.
On the original terminal coordinates its rows are acted on by the
inverse Schur permutation. The finite coefficient identity therefore
only needs to be checked in the coordinates of the upper diagram.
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

abbrev finalBlock := renameBlock G.finalRows (s.lastRow hx)

theorem block_signs :
    (1 : Rows x (s.diagram hx).m → ℤˣ) ∘ G.finalBlock = G.analytic.signs (G.analytic.len+1) ⊕ᵥ 1 := by
  rw [G.terminal_std.signs_eq_one]
  funext i
  cases i <;> rfl

def finalBranch : Matrix (WeylIndex (G.analytic.Y (G.analytic.len + 1)) (s.diagram hx).output)
    (s.Input hx (s.diagram hx).m) ℂ :=
  renameMatrix (s.diagram hx).output G.finalRows.symm *
    (s.branch hx l hc).B.map (Int.cast : ℤ → ℂ)

theorem final_spans : SpansBranchingMaps (fun _ : InfinitePlace s.L ↦ G.finalBlock)
    (s.diagram hx).twist (s.diagram hx).twist G.finalBranch :=
  rename_branch G.finalRows (s.lastRow hx) (s.branch hx l hc).spans

set_option maxHeartbeats 1100000 in
theorem finite_branch (ψ : AlgForm (Rows x (s.diagram hx).m) (s.diagram hx).input
    (s.diagram hx).twist) (w : (s.triangle G.Y).Forms 0 (G.analytic.len + 1)) (c : ℂ)
    (h : ∀ g, (s.branch hx l hc).B.map (Int.cast : ℤ → ℂ) *ᵥ
      ψ.val (U.block (s.lastRow hx) (g,1)) = c • G.terminalMap ha w g)
    (g : Gf s.L (G.analytic.Y (G.analytic.len + 1))) :
    letI := G.terminal_std
    G.finalBranch *ᵥ ψ.val (New.G.blockEmb G.block_signs ((1,g),1)).2 =
      c • ((G.analytic.space (G.analytic.len+1)).toAlgForm (G.final_parameter ha) w).val g := by
  let := G.terminal_std
  rw [finalBranch, ← mulVec_mulVec, block_point G.finalRows (s.lastRow hx) G.block_signs g,
    h, G.terminal_read ha, mulVec_smul]
  exact congrArg (c • ·) (rename_leftInverse (s.diagram hx).output G.finalRows _)

end Colmez.ChosenBottom.Stage.GradedRow
