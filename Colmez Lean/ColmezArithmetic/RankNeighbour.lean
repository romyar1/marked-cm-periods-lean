import ColmezArithmetic.RankPoleMatrix
import ColmezArithmetic.SeesawScaledNeighbour
import ColmezArithmetic.SeesawWeightMatch

/-!
# The actual neighboring matrix in each pair of the chain

The terminal prime and both marked indices come from the branch.
The auxiliary ratio acts only on the last target row of the final
pair. All coset and denominator conditions follow from the resulting
matrix and the support of an integral lift.
-/
noncomputable section
open New Matrix New.stdLattice New.Seesaw New.Exchange New.Space NumberField SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales RankChain Terminal Colmez.Seesaw
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (i : ℕ)

local notation "S₀" => s.factorHalf hx l hc
local notation "a₀" => s.distinguishedRow hx (2*i)
local notation "b₀" => s.distinguishedRow hx (2*i+2)

def scaledRows : Set (Rows x (2*i+2)) := if 2*i+2 = m x then {b₀} else ∅

def pairNeighbour : Gf s.L (UpperCells x i) :=
  scaledNeighbour (Rows x (2*i+1)) (s.row_split hx l hc) a₀ b₀ (s.characters hx l hc).𝔪 (s.scaledRows hx i)

theorem pairNeighbour_poles : PoleMatrix a₀ b₀ S₀ l.N (s.pairNeighbour hx l hc i) :=
  scaled_poles (s.row_split hx l hc) a₀ b₀ (s.characters hx l hc).𝔪 (s.scaledRows hx i)

theorem pairNeighbour_away :
    (pairOrientation (s.characters hx l hc).𝔪).IntegralAway (s.pairNeighbour hx l hc i) (terminalIdem S₀) :=
  scaled_away (s.row_split hx l hc) a₀ b₀ (s.characters hx l hc).𝔪 (s.scaledRows hx i)

namespace GradedRow
variable {s hx l hc} (G : s.GradedRow hx l hc)

local notation "g₀" => s.pairNeighbour hx l hc i
local notation "R₀" => s.scaledRows hx i

structure NeighbourFrame (i : ℕ) where
  poles : Type
  [fin : Fintype poles]
  [dec : DecidableEq poles]
  D : (G.lowerJoint i).Splitting (upperJoint s i) poles
  shift : G.LowerCells i → 𝔸f s.L
  C : Matrix poles (UpperCells x i) (𝔸f s.L)
  integral : IsIntMatrix (Ô s.L) (frameLift D (s.pairNeighbour hx l hc i) C)
  annihilate : (frameLift D (s.pairNeighbour hx l hc i) C)ᴴ *ᵥ shift = 0
  matching : WeightMatch (s.characters hx l hc).𝔪 (s.scaledRows hx i) (frameLift D (s.pairNeighbour hx l hc i) C)

set_option maxHeartbeats 850000 in
def geometry_of_frame [Fact l.N.Prime] (F : G.NeighbourFrame i) : G.PairGeometry i where
  poles := F.poles
  fin := F.fin
  dec := F.dec
  D := F.D
  shift := F.shift
  g := g₀
  C := F.C
  integral := F.integral
  annihilate := F.annihilate
  preimage := s.pole_preimage hx l hc i g₀ (s.pairNeighbour_poles hx l hc i)
  representatives := s.pole_representatives hx l hc i g₀ (s.pairNeighbour_poles hx l hc i)
  away := s.pairNeighbour_away hx l hc i
  denominators := by
    let := F.fin
    let := F.dec
    intro j k
    unfold neighbourMatrix pairNeighbour
    rw [scaled_adjoint]
    exact WeightMatch.divisible (s.characters hx l hc).𝔪 R₀ _ F.integral F.matching _ (idem_mem_Ô _) j k

end GradedRow
end Colmez.ChosenBottom.Stage
