import ColmezArithmetic.RankPairRow
import ColmezArithmetic.RankRegroup
import ColmezArithmetic.RankRowUpper

/-!
# The final pair and the unrestricted upper coefficient

Regroup all consecutive evaluated pairs into a single tensor. Its
iterated upper lift is exactly the composition of the pair operators.
The final local identity is imposed just at the definite subgroup,
on an incoming elementary Bessel coefficient.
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

abbrev lastPair := G.analytic.len / 2

theorem last_pair_eq : 2*G.lastPair+1 = G.analytic.len := by
  obtain ⟨n,hn⟩ := G.odd
  unfold lastPair
  omega

theorem pair_length : 2*(G.lastPair+1) = (s.diagram hx).m := by
  rw [(s.grid hx).1, ← G.length_eq, ← G.last_pair_eq]
  omega

def pairTensor : G.Tuples → s.ChainData hx :=
  regroup (S := s.EdgeData) d G.pair_length

def pairResult (φ : s.UpperAt hx (G.lastPair+1)) : s.UpperForm hx :=
  s.identifyTwist hx (pairEnd (M := fun r ↦ ↥(s.upperForms hx r)) G.pair_length φ)

set_option maxHeartbeats 1200000 in
theorem pair_result (y : ∀ i, Gf s.L (G.analytic.Y i)) (φ : s.Source hx l hc) :
    s.upperLifted hx l hc M B g σ₀ (G.pairTensor d (rowClasses G.analytic G.levelsAt y)) φ =
      G.pairResult (chain (V := s.UpperAt hx) (G.pairStep M B g σ₀ d) y (G.lastPair+1) φ.val) := by
  let b := fun r ↦ (s.upperEdge hx l hc M B g σ₀ r).lift
  exact congrArg (s.identifyTwist hx) (regroup_lift (S := s.EdgeData)
    (M := fun r ↦ ↥(s.upperForms hx r)) b
    (fun z ↦ d (rowClasses G.analytic G.levelsAt z)) G.pair_length y φ.val)

def Last : Prop :=
  ∀ (ξ : ∀ i, GInf s.L (G.analytic.signs i)) (t : (s.Input hx (2*G.lastPair) → ℂ) →ₗ[ℂ] ℂ),
    ∃ u : (s.Input hx (s.diagram hx).m → ℂ) →ₗ[ℂ] ℂ, ∀ y φ h,
      G.analytic.finalPair ξ y G.finalGrade G.lastPair G.last_pair_eq
        (G.coefficientAt G.lastPair (Nat.le_of_succ_le G.last_pair_eq.le) t φ)
          (G.finalGrade.inclX h) =
        algFormCoeff 1 u (G.pairResult (G.pairStep M B g σ₀ d G.lastPair y φ))
          (New.G.blockEmb G.block_signs (G.finalGrade.inclX h,1))

set_option maxHeartbeats 1300000 in
theorem top_of_pairs (hm : G.Middle M B g σ₀ d) (hl : G.Last M B g σ₀ d) :
    G.TopCoefficient t₀ M B g σ₀ (G.pairTensor d) := by
  intro ξ
  obtain ⟨t,ht⟩ := G.even_of_middle M B g σ₀ d t₀ hm G.lastPair
    (Nat.le_of_succ_le G.last_pair_eq.le) ξ
  obtain ⟨u,hu⟩ := hl ξ t
  refine ⟨u, fun y φ h ↦ ?_⟩
  have he := hu y (chain (V := s.UpperAt hx) (G.pairStep M B g σ₀ d) y G.lastPair φ.val) h
  rw [← ht y φ.val, AnalyticRow.finalPair, beforeLast_unfold] at he
  rw [G.pair_result M B g σ₀ d y φ]
  exact he

end Colmez.ChosenBottom.Stage.GradedRow
