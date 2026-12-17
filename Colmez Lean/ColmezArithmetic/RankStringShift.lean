import ColmezArithmetic.RankNeighbour
import ColmezArithmetic.RankRowEnd
import ColmezArithmetic.SeesawStringShift

/-!
# The string shift in the marked lower chain

Consecutive interior pairs use the actual three graded spaces.
The final pair uses the empty-string grading of the definite
endpoint. In both cases the adjoint of a tensor with the middle
compact rows annihilates the shift.
-/
noncomputable section
open New New.Space New.Grading New.Exchange NumberField Matrix SharedLean.CM
open scoped Classical Kronecker
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (i : Fin (m x/2))

abbrev firstGrade := G.atGrade (2*i.val) (by omega)
abbrev middleGrade := G.atGrade (2*i.val+1) (by omega)

def endGrade (h : ¬ 2*i.val+2 ≤ m x - 1) :
    Grading (G.analytic.space (2*i.val+2)) (l.N : s.L) (G.analytic.Y (2*i.val+2))
      (m x - 1 - (2*i.val+2)) :=
  emptyGrade (by rw [show 2*i.val+2 = G.analytic.len+1 by have := G.length_eq; omega]
                 exact G.terminal_std)
    G.initial.N_ne_zero_and_star_eq _ (by omega)

def pairShift : G.LowerCells i → 𝔸f s.L :=
  if h : 2*i.val+2 ≤ m x - 1 then
    stringShift (G.firstGrade i) (G.middleGrade i) (G.atGrade (2*i.val+2) h)
  else stringShift (G.firstGrade i) (G.middleGrade i) (G.endGrade i h)

abbrev PairRight := compactRows (G.middleGrade i)

abbrev PairLeft := Matrix (G.analytic.Y (2*i.val) ⊕ G.analytic.Y (2*i.val+2))
  (Rows x (2*i.val) ⊕ Rows x (2*i.val+2)) (𝔸f s.L)

theorem pairShift_annihilate (T : G.PairLeft i) :
    (T ⊗ₖ (G.PairRight i)ᵀ)ᴴ *ᵥ G.pairShift i = 0 := by
  rw [pairShift]
  split <;> exact stringShift_orthogonal _ _ _ _

end Colmez.ChosenBottom.Stage.GradedRow
