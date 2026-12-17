import ColmezArithmetic.SeesawDoubleStep
import ColmezArithmetic.RankStringShift
import ColmezArithmetic.RankMovedPoint

/-!
# Interior pairs as two unrestricted Bessel integrals
-/
noncomputable section
open New New.Space New.Grading New.Seesaw NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (i : Fin (m x/2)) (ξ : ∀ r, GInf s.L (G.analytic.signs r))
    (y : ∀ r, Gf s.L (G.analytic.Y r))
    (t : (s.Input hx (2*i.val) → ℂ) →ₗ[ℂ] ℂ) (φ : s.UpperAt hx i.val)

local notation "A₀" => G.firstGrade i
local notation "B₁" => G.middleGrade i
local notation "r₀" => 2*i.val
local notation "r₁" => 2*i.val+1
local notation "r₂" => 2*i.val+2

def movedArrow (r : ℕ) (c : New.G s.L (G.analytic.signs (r+1))) :
    𝒮 ((G.analytic.space r).hom (G.analytic.space (r+1))) :=
  twistedPairWeil (G.analytic.char r) ((ξ r, y r),c) (G.analytic.datum r)

set_option maxHeartbeats 1200000 in
theorem middle_mean (h : r₂ ≤ m x - 1)
    (k : New.G s.L (1 : G.analytic.X (r₂) ⊕ Unit → ℤˣ)) :
    G.analytic.pairOn ξ y i.val h (G.coefficientAt i.val (by change 2*i.val ≤ m x - 1; omega) t φ) k =
      doubleMean A₀ B₁ (G.atGrade (r₂) h) (G.analytic.char (r₀)) (G.analytic.char (r₁))
        (G.movedArrow ξ y (r₀) (ξ (r₁),y (r₁))) (G.movedArrow ξ y (r₁) (ξ (r₂),y (r₂)))
        ((A₀).sourceFn t φ) ((G.atGrade (r₂) h).inclX
          (New.G.reindex (s.rowCompact hx (r₂)) (by rfl) k)) := by
  let C := G.atGrade (r₂) h
  let f := s.rowCompact hx (r₂)
  have e := double_step A₀ B₁ C (s.rowCompact hx (r₀)) (s.rowCompact hx (r₁))
    (G.analytic.char (r₀)) (G.analytic.char (r₁)) (G.analytic.datum (r₀))
    (G.analytic.datum (r₁)) ((A₀).sourceFn t φ)
    (ξ (r₀),y (r₀)) (ξ (r₁),y (r₁)) (ξ (r₂),y (r₂)) ((markedGrade C f).inclX k)
  erw [← marked_step_right C f] at e
  erw [← marked_adelic_incl C f k]
  exact e

end Colmez.ChosenBottom.Stage.GradedRow
