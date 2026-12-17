import New.UpperBound.Seesaw.EdgePairEvaluation
import ColmezArithmetic.RankRationalMiddle
import ColmezArithmetic.RankRationalFrame
import ColmezArithmetic.SeesawDoubleFrame

/-!
# The canonical splitting for an interior pair

Remove the positive grades, then the single hyperbolic plane.
In the second frame the plane coordinate is just the inclusion
of the last summand. No adelic choice remains.
-/
noncomputable section
open New New.Seesaw New.Space New.Grading New.Exchange NumberField Matrix SharedLean.CM
open scoped Classical Kronecker
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (i : Fin (m x/2))
local notation "a₀" => s.distinguishedRow hx (2*i.val)
local notation "b₀" => s.distinguishedRow hx (2*i.val+2)
local notation "H" => markedUnitary (s.row_split hx l hc) a₀ b₀
local notation "η" => (New.Weil.normNegOne (E := s.L) : 𝔸f s.L)
local notation "c₀" => planeValue (s.row_split hx l hc) a₀ b₀
local notation "Z" => Rows x (2*i.val) ⊕ Rows x (2*i.val+2)

local notation "X" => G.analytic.Y (2*i.val) ⊕ G.analytic.Y (2*i.val+2)
variable (h : 2*i.val+2 ≤ m x - 1)
local notation "A₀" => G.firstGrade i
local notation "B₁" => G.middleGrade i
local notation "C₂" => G.atGrade (2*i.val+2) h

def interiorData : DoubleLiftData (Rows x (2*i.val+2)) Unit A₀ B₁ C₂ :=
  middleDoubleLift A₀ B₁ C₂ ⟨string_odd hx i, by omega, by omega, rfl⟩
    (G.outer_card_even i) (by omega)

local notation "L" => G.interiorData i h

set_option maxHeartbeats 1400000 in
def interiorSplitting (h : 2*i.val+2 ≤ m x - 1) : G.RationalSplitting i where
  poles := {k : X × G.analytic.Y (2*i.val+1) //
      0 < ((A₀).gradeOf ⊕ᵥ (G.atGrade (2*i.val+2) h).gradeOf) k.1 - (B₁).gradeOf k.2} ⊕
    Unit × Rows x (2*i.val+1)
  D := (G.interiorData i h).splitting
  middle := by
    let T := G.interiorData i h
    refine (double_middle T).trans ?_
    rw [G.inclusionRaw_middle i h]
    rfl
  C := fromRows 0 1
  included := by
    let T := G.interiorData i h
    refine (double_plane T).trans ?_
    rw [G.isotropicRaw_middle i h]
    rfl

end Colmez.ChosenBottom.Stage.GradedRow
