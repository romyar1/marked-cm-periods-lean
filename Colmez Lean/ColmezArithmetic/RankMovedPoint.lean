import ColmezArithmetic.RankPairRow
import ColmezArithmetic.SeesawFinitePoint

/-!
# Moving the finite point indicators before imposing support

The two arguments of each edge can be chosen in arbitrary principal
cosets. At the terminal end the second argument is one, since the
point of the final group is already the variable of the coefficient.
Consecutive finite data are joined by the two-edge Weil operator.
-/
noncomputable section
open New New.Exchange New.Seesaw New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)

abbrev LowerData (i : ℕ) : Type :=
  ↥((G.analytic.space i).hom (G.analytic.space (i+1))).finitePart

def movedPoint (y : G.Tuples) (i : ℕ) : G.LowerData i :=
  finitePoint (G.analytic.space i) (G.analytic.space (i+1)) (s.characters hx l hc).u
    (o a.Q x) (R x ^ 8) (i+1) (pointDatum (s.characters hx l hc).𝔪.ResidueRing)
    (y i) (if i+1 ≤ G.analytic.len then y (i+1) else ↑(1 : Gf s.L (G.analytic.Y (i+1))))

abbrev pointChar (i : ℕ) : AutChar s.L :=
  (s.characters hx l hc).u.μ (o a.Q x) (R x ^ 8) (i+1)

def originalPoint (i : ℕ) : G.LowerData i :=
  New.vacuumDatum (G.analytic.space i) (G.analytic.space (i+1)) (s.characters hx l hc).𝔪
    (pointDatum (s.characters hx l hc).𝔪.ResidueRing)

set_option maxHeartbeats 900000 in
theorem movedPoint_apply (y : ∀ i, Gf s.L (G.analytic.Y i)) (i : ℕ) :
    G.movedPoint (rowClasses G.analytic G.levelsAt y) i =
      liftWeilFin (pointChar (s := s) (hx := hx) (l := l) (hc := hc) i)
        (y i, if i+1 ≤ G.analytic.len then y (i+1) else 1) (G.originalPoint i) := by
  unfold movedPoint
  split_ifs
  · exact finitePoint_apply (G.analytic.space i) (G.analytic.space (i+1)) (s.characters hx l hc).u
      (o a.Q x) (R x ^ 8) (i+1) (pointDatum (s.characters hx l hc).𝔪.ResidueRing) (y i) (y (i+1))
  · exact finitePoint_apply (G.analytic.space i) (G.analytic.space (i+1)) (s.characters hx l hc).u
      (o a.Q x) (R x ^ 8) (i+1) (pointDatum (s.characters hx l hc).𝔪.ResidueRing) (y i) 1

abbrev Evaluation := ∀ j : ℕ,
  𝒮 ((G.analytic.space (2*j+1)).hom
    (flipSum (G.analytic.space (2*j)) (G.analytic.space (2*j+2)))) →ₗ[ℂ] s.PairData j

def evaluated (ev : G.Evaluation) (y : G.Tuples) (j : ℕ) : s.PairData j :=
  ev j (arrowProduct (G.movedPoint y (2*j)).val (G.movedPoint y (2*j+1)).val)

end Colmez.ChosenBottom.Stage.GradedRow
