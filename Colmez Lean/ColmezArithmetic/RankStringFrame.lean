import ColmezArithmetic.RankStringShift
import ColmezArithmetic.SeesawEvenRows
import ColmezArithmetic.SeesawRowBlocks

/-!
# Constructing the pair geometry from two outer-row matrices

The embedding and integral lift use the same right factor given by
the middle grading. Its parity proves integrality. The block form
of the embedding gives the denominator comparison after correction
at the terminal prime.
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

include hx in
theorem middle_even : ¬ Odd (m x - 1 - (2*i.val+1)) := by
  have := (half_edges hx).1
  rw [Nat.odd_iff]
  omega

theorem pairRight_integral : IsIntMatrix (Ô s.L) (G.PairRight i) :=
  compactRows_integral (G.middleGrade i) (s.rowCompact hx (2*i.val+1))
    (G.spans (2*i.val+1) (by omega)) (middle_even (hx := hx) i)

structure StringFrame (i : Fin (m x/2)) where
  poles : Type
  [fin : Fintype poles]
  [dec : DecidableEq poles]
  D : (G.lowerJoint i).Splitting (upperJoint s i) poles
  C : Matrix poles (UpperCells x i) (𝔸f s.L)
  supported : terminalIdem (s.factorHalf hx l hc) • C = C
  inclusion : G.PairLeft i
  blocks : RowBlocks (s.scaledRows hx i) inclusion
  middle : midFrame D = inclusion ⊗ₖ (G.PairRight i)ᵀ
  lift : G.PairLeft i
  integral : IsIntMatrix (Ô s.L) lift
  lift_eq : frameLift D (s.pairNeighbour hx l hc i) C = lift ⊗ₖ (G.PairRight i)ᵀ

set_option maxHeartbeats 950000 in
def neighbour_of_string (F : G.StringFrame i) : G.NeighbourFrame i where
  poles := F.poles
  fin := F.fin
  dec := F.dec
  D := F.D
  shift := G.pairShift i
  C := F.C
  integral := by
    rw [F.lift_eq]
    exact compactRows_lift (G.middleGrade i) F.integral (G.pairRight_integral i)
  annihilate := by rw [F.lift_eq]; exact G.pairShift_annihilate i F.lift
  matching := by
    let := F.fin
    let := F.dec
    unfold frameLift pairNeighbour
    rw [F.middle]
    exact lifted_match (s.characters hx l hc).𝔪 (s.scaledRows hx i) (s.row_split hx l hc)
      (s.distinguishedRow hx (2*i.val)) (s.distinguishedRow hx (2*i.val+2)) _ _ _ F.supported
      (RowBlocks.matching _ _ F.blocks (G.PairRight i)) (s.terminal_away hx l hc)

def stringGeometry [Fact l.N.Prime] (F : G.StringFrame i) : G.PairGeometry i :=
  G.geometry_of_frame i (G.neighbour_of_string i F)

end Colmez.ChosenBottom.Stage.GradedRow
