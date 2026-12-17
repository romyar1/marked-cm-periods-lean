import ColmezArithmetic.RankOuterBlocks
import ColmezArithmetic.RankStringTensor

/-!
# A splitting with two specified finite blocks suffices

The two blocks are explicit matrices. The first embeds the upper
definite rows. The second is the string vector with the middle rows
free. Its terminal part must factor through the isotropic
frame. The correction, its support and the integral lift then follow.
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
local notation "a₀" => s.distinguishedRow hx (2*i.val)
local notation "b₀" => s.distinguishedRow hx (2*i.val+2)
local notation "H" => markedUnitary (s.row_split hx l hc) a₀ b₀
local notation "η" => (New.Weil.normNegOne (E := s.L) : 𝔸f s.L)
local notation "c₀" => planeValue (s.row_split hx l hc) a₀ b₀
local notation "Z" => Rows x (2*i.val) ⊕ Rows x (2*i.val+2)

def outerPlane : Matrix (G.LowerCells i) (Unit × Rows x (2*i.val+1)) (𝔸f s.L) :=
  extraColumn (G.outerMap i) ⊗ₖ (G.PairRight i)ᵀ

structure OuterSplitting (i : Fin (m x/2)) where
  poles : Type
  [fin : Fintype poles]
  [dec : DecidableEq poles]
  D : (G.lowerJoint i).Splitting (upperJoint s i) poles
  middle : midFrame D = G.outerEmbedding i ⊗ₖ (G.PairRight i)ᵀ
  plane : Matrix poles (Unit × Rows x (2*i.val+1)) (𝔸f s.L)
  included : nullFrame D * plane = terminalIdem (s.factorHalf hx l hc) • G.outerPlane i

local notation "Z₀" => (1 : Matrix (Rows x (2*i.val+1)) (Rows x (2*i.val+1)) (𝔸f s.L))

variable (F : G.OuterSplitting i)

def planeCorrection : Matrix F.poles (UpperCells x i) (𝔸f s.L) :=
  F.plane * (extraRow c₀ ⊗ₖ Z₀)

theorem correction_supported :
    terminalIdem (s.factorHalf hx l hc) • G.planeCorrection i F = G.planeCorrection i F :=
  extra_supported (s.row_split hx l hc) a₀ b₀ F.plane

set_option maxHeartbeats 1000000 in
theorem corrected_frame :
    letI := F.fin
    letI := F.dec
    frameLift F.D (s.pairNeighbour hx l hc i) (G.planeCorrection i F) =
      G.outerLift i ⊗ₖ (G.PairRight i)ᵀ := by
  let := F.fin
  let := F.dec
  rw [frameLift,planeCorrection,← Matrix.mul_assoc,F.included,F.middle,G.outerLift_map]
  rw [Matrix.smul_mul,extra_supported]
  exact outer_tensor (s.row_split hx l hc) a₀ b₀ (s.characters hx l hc).𝔪 (s.scaledRows hx i)
    (G.outerMap i) (G.PairRight i)

def outerFrame : G.StringFrame i where
  poles := F.poles
  fin := F.fin
  dec := F.dec
  D := F.D
  C := G.planeCorrection i F
  supported := G.correction_supported i F
  inclusion := G.outerEmbedding i
  blocks := G.outer_blocks i
  middle := F.middle
  lift := G.outerLift i
  integral := G.outerLift_integral i
  lift_eq := G.corrected_frame i F

end Colmez.ChosenBottom.Stage.GradedRow
