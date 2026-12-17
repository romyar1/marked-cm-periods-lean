import ColmezArithmetic.RankStringShift

/-!
# Returning the compact inclusion to the original row order
-/
noncomputable section
open New New.Space New.Grading NumberField Matrix SharedLean.CM
open scoped Classical

namespace Colmez.RankFilling
open RankChain

variable {E I X T : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] {ε : I → ℤˣ}
    {V : Space E I ε} {N : E} {n : ℕ}

theorem marked_incl (Y : Grading V N T n) (f : X ⊕ Unit ≃ T) (g : Gf E T) :
    (markedGrade Y f).inclXFin (Relabel.finitePart f.symm g) = Y.inclXFin g := by
  have hm : V.ratCoordMatrixFin ((markedGrade Y f).inclXFin (Relabel.finitePart f.symm g)) =
      V.ratCoordMatrixFin (Y.inclXFin g) := by
    rw [ratCoordMatrixFin_inclXFin,ratCoordMatrixFin_inclXFin]
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨i|i,rfl⟩ := Y.indexEquiv.surjective i <;>
      obtain ⟨j|j,rfl⟩ := Y.indexEquiv.surjective j <;>
      simp [gradedBlocks,markedGrade,Relabel.finitePart,U.reindex]
    change g.val.val (f (f.symm i)) (f (f.symm j)) = g.val.val i j
    simp
  exact Subtype.ext (mul_left_cancel (mul_right_cancel (b := V.xFin⁻¹) (Units.ext hm)))

end Colmez.RankFilling
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)

theorem inclAt_grade (r : ℕ) (h : r ≤ m x - 1) (p : Gf s.L (Rows x r)) :
    G.inclAt r p = (G.atGrade r h).inclXFin p := by
  rw [inclAt,dite_eq_left (show r ≤ G.analytic.len from h)]
  exact marked_incl (G.atGrade r h) (s.rowCompact hx r) p

end Colmez.ChosenBottom.Stage.GradedRow
