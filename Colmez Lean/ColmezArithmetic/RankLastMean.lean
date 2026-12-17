import ColmezArithmetic.RankMiddleMean
import ColmezArithmetic.RankPairTop

/-!
# The terminal pair has no outgoing translation

Transport the endpoint along the equality between the string length and the
second index of this pair. The last lower datum therefore has the identity as
its right translate at all places.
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
    (ξ : ∀ r, GInf s.L (G.analytic.signs r))
    (y : ∀ r, Gf s.L (G.analytic.Y r))
    (k : New.G s.L (1 : G.analytic.Y (G.analytic.len+1) → ℤˣ))

def lastPoint (r : ℕ) (hr : r = G.analytic.len+1) :
    New.G s.L (1 : G.analytic.Y r → ℤˣ) := by
  subst r
  exact k

private def lastGrading (r : ℕ) (hr : r = G.analytic.len+1) :
    Grading (G.analytic.space r) G.analytic.N (G.analytic.Y r) (G.analytic.len-r) :=
  emptyGrade (by rw [hr]; exact G.terminal_std) G.initial.N_ne_zero_and_star_eq _ (by omega)

set_option maxHeartbeats 1100000 in
private theorem final_reindex (n r : ℕ) (he : 2*n+1 = r) (hr : r = G.analytic.len)
    (w : (G.analytic.grading (2*n) (by omega)).besselGroup → ℂ) :
    G.analytic.finalPair ξ y G.finalGrade n (he.trans hr) w (G.finalGrade.inclX k) =
      (G.analytic.grading r hr.le).unfoldStep
        (G.lastGrading (r+1) (by omega)) (G.analytic.char r) (G.analytic.movedDatum ξ y r)
        (G.analytic.beforeLast ξ y n r hr.le he w)
        ((G.lastGrading (r+1) (by omega)).inclX (G.lastPoint k (r+1) (by omega))) := by
  subst hr
  rfl

variable (i : Fin (m x/2))
    (t : (s.Input hx (2*i.val) → ℂ) →ₗ[ℂ] ℂ) (φ : s.UpperAt hx i.val)

local notation "A₀" => G.firstGrade i
local notation "B₁" => G.middleGrade i
local notation "r₀" => 2*i.val
local notation "r₁" => 2*i.val+1
local notation "r₂" => 2*i.val+2

set_option maxHeartbeats 1300000 in
theorem last_mean (h : r₁ = G.analytic.len) :
    G.analytic.finalPair ξ y G.finalGrade i.val h (G.coefficientAt i.val (by omega) t φ)
      (G.finalGrade.inclX k) =
      doubleMean A₀ B₁ (G.endGrade i (by have := G.length_eq; omega))
        (G.analytic.char (r₀)) (G.analytic.char (r₁))
        (G.movedArrow ξ y (r₀) (ξ (r₁),y (r₁))) (G.movedArrow ξ y (r₁) 1)
        ((A₀).sourceFn t φ)
        ((G.endGrade i (by have := G.length_eq; omega)).inclX (G.lastPoint k (r₂) (by omega))) := by
  refine (G.final_reindex ξ y k i.val (r₁) rfl h _).trans ?_
  let C := G.endGrade i (by have := G.length_eq; omega)
  have e := double_step A₀ B₁ C (s.rowCompact hx (r₀)) (s.rowCompact hx (r₁))
    (G.analytic.char (r₀)) (G.analytic.char (r₁)) (G.analytic.datum (r₀))
    (G.analytic.datum (r₁)) ((A₀).sourceFn t φ)
    (ξ (r₀),y (r₀)) (ξ (r₁),y (r₁)) 1 (C.inclX (G.lastPoint k (r₂) (by omega)))
  rw [mul_one] at e
  exact e

end Colmez.ChosenBottom.Stage.GradedRow
