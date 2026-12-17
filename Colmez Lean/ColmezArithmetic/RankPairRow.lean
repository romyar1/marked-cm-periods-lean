import ColmezArithmetic.RankPairTensor
import ColmezArithmetic.RankRowSplit
import ColmezArithmetic.SeesawPairSupport

/-!
# Interior pairs on the marked graded row

At each even position the algebraic coefficient is expressed in the
original row order and pulled back along the marking. The source is
its rank-zero case. The pair identity on just the definite subgroup
propagates through the entire row for all finite arguments.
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

def pairStep (j : ℕ) (y : ∀ i, Gf s.L (G.analytic.Y i)) :
    s.UpperAt hx j →ₗ[ℂ] s.UpperAt hx (j+1) :=
  s.applyPair hx l hc M B g σ₀ j (d (rowClasses G.analytic G.levelsAt y) j)

def coefficientAt (j : ℕ) (hj : 2*j ≤ G.analytic.len)
    (t : (s.Input hx (2*j) → ℂ) →ₗ[ℂ] ℂ) (φ : s.UpperAt hx j)
    (r : (G.analytic.grading (2*j) hj).besselGroup) : ℂ :=
  (G.atGrade (2*j) hj).sourceFn t φ
    (markedBessel (G.atGrade (2*j) hj) (s.rowCompact hx (2*j)) r)

theorem odd : Odd G.analytic.len := stage_string_odd hx

theorem equivariantAt (j : ℕ) (hj : 2*j ≤ G.analytic.len)
    (t : (s.Input hx (2*j) → ℂ) →ₗ[ℂ] ℂ) (φ : s.UpperAt hx j) :
    (G.analytic.grading (2*j) hj).IsEquivariant (G.coefficientAt j hj t φ) := by
  have h : Odd (G.analytic.len - 2*j) := by
    obtain ⟨n,hn⟩ := G.odd
    exact ⟨n-j,by omega⟩
  exact marked_equivariant (G.atGrade (2*j) hj) (s.rowCompact hx (2*j))
    (isEquivariant_sourceFn _ h t φ)

abbrev Middle :=
  G.analytic.InteriorPairs (M := s.UpperAt hx)
    (H := fun j ↦ (s.Input hx (2*j) → ℂ) →ₗ[ℂ] ℂ) G.coefficientAt (G.pairStep M B g σ₀ d)

abbrev EvenCoefficients :=
  G.analytic.EvenOn (M := s.UpperAt hx)
    (H := fun j ↦ (s.Input hx (2*j) → ℂ) →ₗ[ℂ] ℂ) G.coefficientAt (G.pairStep M B g σ₀ d) t₀

theorem even_of_middle (h : G.Middle M B g σ₀ d) : G.EvenCoefficients M B g σ₀ d t₀ :=
  even_on_of_pairs G.analytic (M := s.UpperAt hx) (H := fun j ↦ (s.Input hx (2*j) → ℂ) →ₗ[ℂ] ℂ)
    G.coefficientAt (G.pairStep M B g σ₀ d) G.odd G.equivariantAt h t₀

end Colmez.ChosenBottom.Stage.GradedRow
