import ColmezArithmetic.SeesawEndLift
import ColmezArithmetic.RankRationalLast
import ColmezArithmetic.RankRationalMiddle
import ColmezArithmetic.RankRationalFrame
import ColmezArithmetic.SeesawDoubleFrame

/-!
# The canonical splitting for the terminal pair

The norm identity supplies the final unit vector and the endpoint
order identifies it with the marked coordinate. The plane field is
zero, since no hyperbolic plane survives at this step.
-/
noncomputable section
open New New.Seesaw New.Space New.Grading New.Exchange NumberField Matrix SharedLean.CM
open scoped Classical Kronecker

namespace Colmez.RankFilling

theorem emptyGrade_index {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {V : Space E ι ε} (h : V.IsStd)
    {N : E} (hN : N ≠ 0 ∧ star N = N) (n : ℕ) (hn : n = 0) :
    (emptyGrade h hN n hn).indexEquiv ∘ Sum.inl = id := by
  subst n
  rfl

end Colmez.RankFilling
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

def terminalData (h : ¬ 2*i.val+2 ≤ m x - 1) :
    DoubleLiftData (Rows x (2*i.val+2)) Empty A₀ B₁ (G.endGrade i h) := by
  have hp : ((s.branch hx l hc).z : s.L) * star ((s.branch hx l hc).z : s.L) = l.N := by
    rw [← coe_star_ringOfIntegers]
    change (((s.branch hx l hc).z * star (s.branch hx l hc).z : 𝓞 s.L) : s.L) = _
    simp [(s.branch hx l hc).norm]
  exact orderedLastLift A₀ B₁ (G.endGrade i h)
    (pairEndOrder s hx (2*i.val+2) (by omega))
    ⟨string_odd hx i, by omega, by omega, rfl⟩ (G.outer_card_even i) hp (by omega)

set_option maxHeartbeats 1200000 in
theorem terminalData_raw (h : ¬ 2*i.val+2 ≤ m x - 1) :
    (G.terminalData i h).zeroPart.incl.submatrix id Sum.inr = G.inclusionRaw i := by
  erw [terminalData,orderedLast_definite,G.inclusionRaw_last i h]
  have he : (G.endGrade i h).indexEquiv ∘ Sum.inl = id := emptyGrade_index _ _ _ _
  have he' : Sum.inr (α := G.analytic.Y (2*i.val)) ∘ (G.endGrade i h).indexEquiv ∘ Sum.inl =
      Sum.inr := by rw [he]; rfl
  erw [he',pairEndOrder_last]
  rfl

set_option maxHeartbeats 1500000 in
def terminalSplitting (h : ¬ 2*i.val+2 ≤ m x - 1) : G.RationalSplitting i where
  poles := {k : X × G.analytic.Y (2*i.val+1) //
      0 < ((A₀).gradeOf ⊕ᵥ (G.endGrade i h).gradeOf) k.1 - (B₁).gradeOf k.2} ⊕
    Empty × Rows x (2*i.val+1)
  D := (G.terminalData i h).splitting
  middle := by
    let T := G.terminalData i h
    refine (double_middle T).trans ?_
    erw [G.terminalData_raw i h]
    rfl
  C := 0
  included := by
    erw [Matrix.mul_zero,G.isotropicRaw_last i h,zero_kronecker]
    rfl

end Colmez.ChosenBottom.Stage.GradedRow
