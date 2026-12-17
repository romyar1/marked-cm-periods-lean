import ColmezArithmetic.RankLastMean
import ColmezArithmetic.RankRationalLast

/-!
# Transport of the coefficient at the empty-string endpoint

The standard definite inclusion has the same adèlic matrix as its argument.
This identifies the extra-coordinate embedding of the last double lift
with the block embedding used for branching, including the final twist.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.RankFilling

theorem empty_block {E I J : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ε : I → ℤˣ} {V : Space E I ε} (h : V.IsStd)
    {N : E} (hN : N ≠ 0 ∧ star N = N) (n : ℕ) (hn : n = 0)
    {e : I ⊕ Unit ≃ J} (hs : (1 : J → ℤˣ) ∘ e = ε ⊕ᵥ 1)
    (g : New.G E (1 : I → ℤˣ)) :
    New.G.blockEmb (e := e) Sum.elim_one_one.symm (g,1) =
      New.G.blockEmb hs ((emptyGrade h hN n hn).inclX g,1) := by
  subst n
  have hi : ((emptyGrade h hN 0 rfl).inclX g).adeleMatrix = g.adeleMatrix := by
    have he := (emptyGrade h hN 0 rfl).ratCoordMatrix_inclX g
    simpa [← Matrix.ext_iff, ratCoordMatrix_eq, IsStd.point_eq_one, emptyGrade, gradedBlocks]
      using he
  exact New.G.ext_adeleMatrix (by simp [New.G.blockEmb, hi])

theorem coefficient_twist {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {κ : InfinitePlace E → ℕ → ℕ} {e d : InfinitePlace E → ℤ} (h : e = d)
    (t : (WeylIndex I κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm I κ e) (g : New.G E (1 : I → ℤˣ)) :
    algFormCoeff 1 t φ g = algFormCoeff 1 t
      (Submodule.inclusion (show AlgForm I κ e ≤ AlgForm I κ d from le_of_eq (by rw [h])) φ) g := by
  subst d
  rfl

end Colmez.RankFilling
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (k : New.G s.L (1 : G.analytic.Y (G.analytic.len+1) → ℤˣ))

private def rawRows (hx : 8 ≤ x) (r : ℕ) (hr : r = m x) : RowIndex x r ≃ EndRows x := by
  subst r
  exact endpointRows x hx

private def upperRows (s : a.Stage x) (hx : 8 ≤ x) (q : ℕ) (hq : q = (s.diagram hx).m) :
    EndRows x ⊕ Unit ≃ Rows x q := by
  subst q
  exact s.lastRow hx

omit [WeilData s.L] in
private theorem order_eq (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ)
    (hr : r = m x) (e : r = (s.diagram hx).m) :
    pairEndOrder s hx r hr = renameBlock (rawRows hx r hr) (upperRows s hx r e) := by
  subst hr
  rfl

def covectorAt (s : a.Stage x) (hx : 8 ≤ x) (q : ℕ) (hq : q = (s.diagram hx).m)
    (t : (s.Input hx q → ℂ) →ₗ[ℂ] ℂ) : (s.Input hx (s.diagram hx).m → ℂ) →ₗ[ℂ] ℂ :=
  hq ▸ t

private def upperAtEnd (s : a.Stage x) (hx : 8 ≤ x) (q : ℕ) (hq : q = (s.diagram hx).m)
    (φ : s.upperForms hx q) : s.UpperForm hx :=
  s.identifyTwist hx (hq ▸ φ)

set_option maxHeartbeats 1100000 in
private theorem coefficient_at_end (r q : ℕ) (hr : r = G.analytic.len+1)
    (hq : q = (s.diagram hx).m)
    (t : (s.Input hx q → ℂ) →ₗ[ℂ] ℂ) (φ : s.upperForms hx q) :
    algFormCoeff 1 t φ (New.G.blockEmb (e := renameBlock (rawRows hx r (hr.trans G.length_eq))
      (upperRows s hx q hq)) Sum.elim_one_one.symm (G.lastPoint k r hr,1)) =
      algFormCoeff 1 (covectorAt s hx q hq t) (upperAtEnd s hx q hq φ)
        (New.G.blockEmb G.block_signs (G.finalGrade.inclX k,1)) := by
  subst hr hq
  have hi := empty_block G.terminal_std G.initial.N_ne_zero_and_star_eq
    (G.analytic.len - (G.analytic.len+1)) (by omega) G.block_signs k
  change algFormCoeff 1 t φ (New.G.blockEmb (e := G.finalBlock) Sum.elim_one_one.symm (k,1)) =
    algFormCoeff 1 t (s.identifyTwist hx φ) (New.G.blockEmb G.block_signs (G.finalGrade.inclX k,1))
  rw [hi]
  exact coefficient_twist (s.diagram hx).final_twist t φ _

theorem last_coefficient (t : (s.Input hx (2*(G.lastPair+1)) → ℂ) →ₗ[ℂ] ℂ)
    (φ : s.UpperAt hx (G.lastPair+1)) :
    algFormCoeff 1 t φ (New.G.blockEmb (e := pairEndOrder s hx (2*(G.lastPair+1))
      (G.pair_length.trans (s.grid hx).1)) Sum.elim_one_one.symm
      (G.lastPoint k (2*(G.lastPair+1)) (by have := G.last_pair_eq; omega),1)) =
      algFormCoeff 1 (covectorAt s hx _ G.pair_length t) (G.pairResult φ)
        (New.G.blockEmb G.block_signs (G.finalGrade.inclX k,1)) := by
  rw [order_eq s hx _ _ G.pair_length]
  exact G.coefficient_at_end k _ _ (by have := G.last_pair_eq; omega) G.pair_length t φ

end Colmez.ChosenBottom.Stage.GradedRow
