import ColmezArithmetic.SeesawStringAction
import ColmezArithmetic.RankStringInclusion
import Lib.Weil.Periods.ConstantTerm

/-!
# The actual shift is fixed by the three compact inclusions

On the endpoint we use the trivial third element. The determinants
of all the included elements agree with those on the upper rows.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw New.WeilData New.Weil NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J K X Y Z : Type} [Field E] [CMType E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {ε : I → ℤˣ} {η : J → ℤˣ} {ζ : K → ℤˣ} {V : Space E I ε} {W : Space E J η}
    {U : Space E K ζ} {N : E} {p q r : ℕ}
    (A : Grading V N X p) (B : Grading W N Y q) (C : Grading U N Z r)
    [Fintype Z] [WeilData E]

theorem finite_string_fixed (g : Gf E X) (h : Gf E Y) (k : Gf E Z) :
    (jointElement ε η ζ (A.inclXFin g) (B.inclXFin h) (C.inclXFin k)).2 *ᵥ
      stringShift A B C = stringShift A B C := by
  simpa only [inclX_inr,jointElement] using stringShift_fixed A B C (1,g) (1,h) (1,k)

end Colmez.Seesaw

open New New.Space New.Grading New.Exchange New.Seesaw NumberField Matrix SharedLean.CM
open scoped Classical Kronecker
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (i : Fin (m x/2))

theorem inclAt_det (u : ℕ) (p : Gf s.L (Rows x u)) (hp : m x ≤ u → p = 1) :
    New.G.det ((1,G.inclAt u p) : New.G s.L (G.analytic.signs u)) =
      New.G.det ((1,p) : New.G s.L (1 : Rows x u → ℤˣ)) := by
  by_cases hu : u ≤ m x - 1
  · rw [G.inclAt_grade u hu]
    simpa only [inclX_inr] using! det_inclX (g := (1,p)) (G.atGrade u hu)
  · rw [hp (by omega),G.inclAt_one]
    change New.G.det (1 : New.G s.L (G.analytic.signs u)) =
      New.G.det (1 : New.G s.L (1 : Rows x u → ℤˣ))
    rw [map_one,map_one]

set_option maxHeartbeats 1200000 in
theorem pairShift_fixed (p : Gf s.L (Rows x (2*i.val))) (q : Gf s.L (Rows x (2*i.val+1)))
    (r : Gf s.L (Rows x (2*i.val+2))) (hr : 2*i.val+2 = m x → r = 1) :
    (jointElement (G.analytic.signs (2*i.val)) (G.analytic.signs (2*i.val+1))
      (G.analytic.signs (2*i.val+2)) (G.inclAt (2*i.val) p) (G.inclAt (2*i.val+1) q)
        (G.inclAt (2*i.val+2) r)).2 *ᵥ G.pairShift i = G.pairShift i := by
  rw [G.inclAt_grade (2*i.val) (by omega),G.inclAt_grade (2*i.val+1) (by omega),pairShift]
  split
  · rename_i h
    rw [G.inclAt_grade (2*i.val+2) h]
    exact finite_string_fixed (G.firstGrade i) (G.middleGrade i) (G.atGrade _ h) p q r
  · rename_i h
    rw [hr (by omega),G.inclAt_one]
    have hz := finite_string_fixed (G.firstGrade i) (G.middleGrade i) (G.endGrade i h) p q 1
    rw [map_one] at hz
    exact hz

end Colmez.ChosenBottom.Stage.GradedRow
