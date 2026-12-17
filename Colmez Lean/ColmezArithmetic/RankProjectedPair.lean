import ColmezArithmetic.RankArrowGluing
import ColmezArithmetic.RankBothActions
import ColmezArithmetic.SeesawJoinedSupport
import ColmezArithmetic.SeesawOrientedCost

/-!
# The lattice input to each marked finite evaluation

The data specify an actual splitting, vector, neighboring isometry,
integral frame and comparison of matrix entries. Only the terminal
coset representatives must be identified. The classes away from
the terminal prime and their order bound are derived internally.
-/
noncomputable section
open New New.Seesaw New.Exchange New.stdLattice Matrix New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)

abbrev LowerCells (i : ℕ) := PairCells (G.analytic.Y (2*i)) (G.analytic.Y (2*i+1))
  (G.analytic.Y (2*i+2))

local notation "e₀" => terminalIdem (s.factorHalf hx l hc)
local notation "a₀" => s.joinedTerminal hx l hc

structure PairGeometry (i : ℕ) where
  poles : Type
  [fin : Fintype poles]
  [dec : DecidableEq poles]
  D : (G.lowerJoint i).Splitting (upperJoint s i) poles
  shift : G.LowerCells i → 𝔸f s.L
  g : Gf s.L (UpperCells x i)
  C : Matrix poles (UpperCells x i) (𝔸f s.L)
  integral : IsIntMatrix (Ô s.L) (frameLift D g C)
  annihilate : (frameLift D g C)ᴴ *ᵥ shift = 0
  preimage : ∀ y, g⁻¹.val.val *ᵥ a₀ i y ∈ stdLattice s.L (UpperCells x i)
  representatives : ∀ w ∈ stdLattice s.L (UpperCells x i),
    ∃! y, e₀ • (g.val.val *ᵥ w) - a₀ i y ∈ stdLattice s.L (UpperCells x i)
  away : (pairOrientation (s.characters hx l hc).𝔪).IntegralAway g e₀
  denominators : ∀ j k, ∃ u ∈ Ô s.L, sideWeight (s.characters hx l hc).𝔪 j * neighbourMatrix D g C j k *
    (1-e₀) = u * sideWeight (s.characters hx l hc).𝔪 k


def transfer {i : ℕ} (P : G.PairGeometry i) :
    𝒮 (G.lowerJoint i) →ₗ[ℂ] 𝒮 (upperJoint s i) := by
  letI := P.fin
  letI := P.dec
  exact translatedProjection P.D P.shift

theorem terminal_supported (i : ℕ) (y : s.GlueIndex hx l hc i) :
    e₀ • a₀ i y = a₀ i y := by
  refine joined_supported _ _ ?_ ?_
  · intro q
    simp only [columnShift,terminalColumn,Function.comp_apply]
    split <;> simp [pole_supported]
  · intro q
    simp only [rowShift,terminalRow,Function.comp_apply]
    split <;> simp [star_pole_supported]

variable (P : ∀ i : Fin (m x/2), G.PairGeometry i)

def finiteMap : G.JointMap :=
  fun j ↦ if h : j < m x/2 then G.transfer (P ⟨j,h⟩) else 0

theorem finiteMap_mem : G.PreservesFinite (G.finiteMap P) := by
  intro i hi f hf
  rw [finiteMap,dite_eq_left hi]
  let := (P ⟨i,hi⟩).fin
  let := (P ⟨i,hi⟩).dec
  exact translatedProjection_finite (P ⟨i,hi⟩).D (P ⟨i,hi⟩).shift hf

end Colmez.ChosenBottom.Stage.GradedRow
