import ColmezArithmetic.RankPairRow
import ColmezArithmetic.LiftTheorem

/-!
# Split vanishing from the last finite tensor action

The only local condition left at a split point is an equation on the
two-edge tensor. The proof uses the actual source residue operators
and the actual upper kernels, with no hypothesis on previous points.
-/
noncomputable section
open New New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (d : G.Tuples → ∀ j, s.PairData j)
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)

def OutgoingFixed : Prop :=
  ∀ j (hj : 2*(j+1) ≤ G.analytic.len), ∀ w ∈ s.rowPlaces hx l hc,
    ∀ y : ∀ i, Gf s.L (G.analytic.Y i),
      (G.analytic.grading (2*(j+1)) hj).LatticeSplitsAt w (y (2*(j+1))) →
        let t := d (rowClasses G.analytic G.levelsAt y) j
        s.outgoing hx l hc M B g σ₀ j w t = t


omit [WeilData s.L] in
theorem source_translate (w : FinPlace s.L) (φ : s.Source hx l hc) :
    ((s.action hx l hc).U w φ).val = s.upperTranslate hx l hc 0 w φ.val := rfl

set_option maxHeartbeats 700000 in
theorem pair_translate (j : ℕ) (hj : 2*(j+1) ≤ G.analytic.len)
    (w : FinPlace s.L) (hw : w ∈ s.rowPlaces hx l hc)
    (y : ∀ i, Gf s.L (G.analytic.Y i)) (v : s.UpperAt hx j) :
    G.pairStep M B g σ₀ d j y (s.upperTranslate hx l hc (2*j) w v) =
      s.upperTranslate hx l hc (2*(j+1)) w (G.pairStep M B g σ₀ d j y v) :=
  s.applyPair_translate hx l hc M B g σ₀ j (hj.trans (Nat.sub_le _ _)) w hw
    (d (rowClasses G.analytic G.levelsAt y) j) v

set_option maxHeartbeats 700000 in
theorem pair_fixed (hf : G.OutgoingFixed M B g σ₀ d)
    (j : ℕ) (hj : 2*(j+1) ≤ G.analytic.len)
    (w : FinPlace s.L) (hw : w ∈ s.rowPlaces hx l hc)
    (y : ∀ i, Gf s.L (G.analytic.Y i))
    (hsp : (G.analytic.grading (2*(j+1)) hj).LatticeSplitsAt w (y (2*(j+1)))) (v : s.UpperAt hx j) :
    s.upperTranslate hx l hc (2*(j+1)) w (G.pairStep M B g σ₀ d j y v) =
      G.pairStep M B g σ₀ d j y v := by
  let z := d (rowClasses G.analytic G.levelsAt y) j
  have h := s.applyPair_outgoing hx l hc M B g σ₀ j w z v
  exact h.symm.trans (congrArg (fun b ↦ s.applyPair hx l hc M B g σ₀ j b v) (hf j hj w hw y hsp))

set_option maxHeartbeats 1000000 in
theorem split_of_pairs (hm : G.Middle M B g σ₀ d) (hf : G.OutgoingFixed M B g σ₀ d) :
    G.SplitZero (s.action hx l hc) t₀ := by
  let T := fun i ↦ s.upperTranslate hx l hc (2*i)
  let U := ↥(s.Source hx l hc)
  have hi := @invariant_of_even s.L _ _ _ G.analytic (s.UpperAt hx)
    (fun j ↦ (s.Input hx (2*j) → ℂ) →ₗ[ℂ] ℂ) _ _ G.coefficientAt (G.pairStep M B g σ₀ d) T
    (s.rowPlaces hx l hc) U (inferInstanceAs (AddCommGroup U)) (inferInstanceAs (Module ℂ U))
    (s.action hx l hc).U (fun φ ↦ φ.val) t₀ G.odd (G.even_of_middle M B g σ₀ d t₀ hm)
    (fun w _ φ ↦ source_translate (s := s) (hx := hx) (l := l) (hc := hc) w φ) (G.pair_translate M B g σ₀ d) (G.pair_fixed M B g σ₀ d hf)
  exact G.split_of_invariant (s.action hx l hc) t₀ rfl hi

end Colmez.ChosenBottom.Stage.GradedRow
