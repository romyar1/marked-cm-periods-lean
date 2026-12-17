import ColmezArithmetic.SeesawPrincipal
import ColmezArithmetic.RankMovedPoint
import ColmezArithmetic.RankPairTop
import ColmezArithmetic.StageTerminal

/-!
# The actual compact summation set of the marked row

The tuple has one residue matrix at every strictly intermediate
position. It is extended by the identity elsewhere, including both
endpoints. The tensor is regrouped with exactly the number of pairs
used in the terminal local computation.
-/
noncomputable section
open New New.Exchange New.Space Matrix New.Grading NumberField SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)

abbrev cutRows := (List.range' 1 G.analytic.len).toFinset
abbrev CompactTuples := Choices G.compactCosets (List.range' 1 G.analytic.len)

abbrev ResidueTuples := ∀ i : ↥G.cutRows, GL (G.analytic.Y i.val) (s.characters hx l hc).𝔪.ResidueRing

def residueEquiv : G.ResidueTuples ≃ G.CompactTuples :=
  Equiv.piCongrRight fun i ↦ principalEquiv (s.characters hx l hc).𝔪
    (G.compactCosets i.val) (G.compactCosets_iff i.val)

def representatives (u : G.ResidueTuples) (i : ℕ) : stdLevel s.L (G.analytic.Y i) :=
  if h : i ∈ G.cutRows then New.Rows.liftMod (u ⟨i,h⟩) else 1

def classes (u : G.ResidueTuples) : G.Tuples :=
  rowClasses G.analytic G.levelsAt (fun i ↦ (G.representatives u i).val)

theorem classes_eq (u : G.ResidueTuples) :
    fillChoices G.compactCosets G.initialClass (G.residueEquiv u) = G.classes u := by
  funext i
  by_cases h : i ∈ G.cutRows
  · unfold fillChoices classes rowClasses representatives
    dsimp only
    rw [dite_eq_left h, dite_eq_left h]
    rfl
  · unfold fillChoices classes rowClasses representatives
    dsimp only
    rw [dite_eq_right h, dite_eq_right h]
    rfl

theorem tensorSum_residue {V : Type*} [AddCommGroup V] (d : G.Tuples → V) :
    G.tensorSum d = ∑ u : G.ResidueTuples, d (G.classes u) := by
  unfold tensorSum
  rw [sum_choices _ _ _ (List.nodup_range' 1 (by decide)), ← G.residueEquiv.sum_comp]
  exact Finset.sum_congr rfl fun u _ ↦ congrArg d (G.classes_eq u)

private theorem pairLength_congr {S' : ℕ → Type} [∀ r, AddCommGroup (S' r)] [∀ r, Module ℂ (S' r)]
    {p q n : ℕ} (h : 2*p = n) (h' : 2*q = n)
    {U V : Type} (f : U → V) (d : V → ∀ j, S' (2*j) ⊗[ℂ] S' (2*j+1)) (u : U) :
    regroup (S := S') d h (f u) = regroup (S := S') (fun x ↦ d (f x)) h' u := by
  have : p = q := by omega
  subst q
  rfl

theorem pair_sum (ev : G.Evaluation) :
    G.tensorSum (G.pairTensor (G.evaluated ev)) =
      ∑ u : G.ResidueTuples, regroup (S := s.EdgeData) (fun z ↦ G.evaluated ev (G.classes z))
        ((half_edges hx).1.trans (s.grid hx).1.symm) u := by
  rw [G.tensorSum_residue]
  exact Finset.sum_congr rfl fun u _ ↦ pairLength_congr (S' := s.EdgeData)
    G.pair_length _ G.classes (G.evaluated ev) u

end Colmez.ChosenBottom.Stage.GradedRow
