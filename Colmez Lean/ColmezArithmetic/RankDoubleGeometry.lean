import ColmezArithmetic.RankDoubleMiddle
import ColmezArithmetic.RankDoubleLast
import ColmezArithmetic.SeesawDoubleAction

/-!
# Canonical geometry and equivariance for every marked pair

The two exceptional features of the terminal pair are the relabeling
of the new row and the identity action on the last definite space.
The same zero-term theorem then applies to both kinds of pairs.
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
local notation "A₀" => G.firstGrade i
local notation "B₁" => G.middleGrade i

def canonicalSplitting : G.RationalSplitting i :=
  if h : 2*i.val+2 ≤ m x - 1 then G.interiorSplitting i h else G.terminalSplitting i h

variable [Fact l.N.Prime]

def canonicalGeometry (i : Fin (m x/2)) : G.PairGeometry i :=
  G.stringGeometry i (G.outerFrame i (G.finiteSplitting i (G.canonicalSplitting i)))

theorem canonical_transfer :
    letI := (G.canonicalSplitting i).fin
    letI := (G.canonicalSplitting i).dec
    G.transfer (G.canonicalGeometry i) =
      translatedProjection (G.canonicalSplitting i).D (G.pairShift i) := rfl

set_option maxHeartbeats 1200000 in
theorem transfer_interior (h : 2*i.val+2 ≤ m x - 1) :
    G.transfer (G.canonicalGeometry i) = doubleProjection (G.interiorData i h) := by
  rw [G.canonical_transfer i,canonicalSplitting,pairShift,dite_eq_left h,dite_eq_left h]
  rfl

set_option maxHeartbeats 1200000 in
theorem transfer_terminal (h : ¬ 2*i.val+2 ≤ m x - 1) :
    G.transfer (G.canonicalGeometry i) = doubleProjection (G.terminalData i h) := by
  rw [G.canonical_transfer i,canonicalSplitting,pairShift,dite_eq_right h,dite_eq_right h]
  rfl

set_option maxHeartbeats 1600000 in
theorem canonical_intertwines : G.Intertwines (G.finiteMap G.canonicalGeometry) := by
  intro j hj p q t ht
  let i : Fin (m x/2) := ⟨j,hj⟩
  rw [finiteMap,dite_eq_left hj,G.inclAt_grade (2*j) (by omega),G.inclAt_grade (2*j+1) (by omega)]
  by_cases h : 2*j+2 ≤ m x - 1
  · rw [G.transfer_interior i h,G.inclAt_grade (2*j+2) h]
    exact double_intertwines (G.interiorData i h) _ _ p q t t rfl
  · rw [G.transfer_terminal i h,ht (by omega),G.inclAt_one]
    have he := double_intertwines (G.terminalData i h)
      (pointChar (s := s) (hx := hx) (l := l) (hc := hc) (2*j))
      (pointChar (s := s) (hx := hx) (l := l) (hc := hc) (2*j+1))
      p q 1 1 (map_one _)
    rw [map_one] at he
    exact he

end Colmez.ChosenBottom.Stage.GradedRow
