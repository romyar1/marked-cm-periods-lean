import ColmezArithmetic.StageRank

/-!
# Stacking the unexpanded upper images

Use the adelic functions themselves to choose the evaluation points.
After that choice, all the intermediate classes, gluing vectors, and
external displacements enter the expansion of each evaluated column.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix Module Real Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    (M : MarkedSplitting ω j τ s.field) (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (g : B.Fock) (A : CMModel (ω.comp j) S) (D : Budget a)
    (u : (B.L →+* ℂ) → ℝ)

attribute [local instance] LevelsData.classes
local instance (l : s.Levels) : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩

abbrev Points := Gf s.L (EndRows x)
abbrev tensor (P : Finset s.Points) := Arch.stack (↥P) (EndRows x) (s.diagram hx).output

variable {r : ℕ} (y : Fin r → s.Points → s.Output hx → B.L)

def edgeCost (σ : B.L →+* ℂ) (r : ℕ) :=
  (s.edges hx l M B g A D (s.primitiveProfile M B u) r).cost σ

/-- The pointwise identity, before taking the tensor norm, together
with the bounds on each term. The class multiplicity and the final
restriction norm are computed by the chosen branch. -/
structure ClassSum (σ : B.L →+* ℂ) (i : Fin r) where
  Z : Type
  [external : Fintype Z]
  ρ : ℂ →+* ℂ
  ψ : Z → ℂ
  ξ : s.Points → s.Summands hx l d Z → ∀ j, s.Input hx j → ℂ
  identity : ∀ p, σ ∘ y i p = ∑ t : s.Summands hx l d Z,
    ψ t.1 • s.term hx l b₀ ρ (ξ p t (s.diagram hx).m)
  coefficients : (∑ z, ‖ψ z‖) ≤ ((l.p₀ * l.p₁ : ℕ) : ℝ) ^ (3 * s.f * m x * rankMax x ^ 2)
  short : ∀ p t, weylNormSq (ρ ∘ ξ p t 0) ≤ s.rawShort
  step : ∀ p t j, j < m x → √(weylNormSq (ρ ∘ ξ p t (j + 1))) ≤
    exp (s.edgeCost hx l M B g A D u σ j / 2) * √(weylNormSq (ρ ∘ ξ p t j))

attribute [local instance] ClassSum.external

theorem separating_points (σ₀ : B.L →+* ℂ)
    (hy : LinearIndependent ℂ (fun i p => σ₀ ∘ y i p)) :
    ∃ P : Finset s.Points, Fintype.card (↥P) ≤ r ∧
      Function.Injective ((evaluationMatrix y P).map σ₀).mulVec := by
  obtain ⟨P, hp, h⟩ := exists_injective_evaluation hy
  exact ⟨P, by simpa only [Fintype.card_coe, Fintype.card_fin] using hp, h⟩

set_option maxHeartbeats 600000 in
theorem stack_expansion (hc : Scales.D x * Scales.A x = T x)
    (hb : s.ClassBound hx l d b₀) (P : Finset s.Points)
    (hp : Fintype.card (↥P) ≤ finrank ℂ (s.sourceSpace hx l d))
    (σ : B.L →+* ℂ) (i : Fin r) (e : s.ClassSum hx l d b₀ M B g A D u y σ i) :
    Nonempty (Arch.Expansion
      (‖hilbertColumns ((s.tensor hx P).map (Int.cast : ℤ → ℂ) *
        (evaluationMatrix y P).map σ) i‖ ^ 2)
      (m x) (s.edgeCost hx l M B g A D u σ) (s.stackCost l) (s.coeffCost l)
      s.sourceCost (s.branchCost hx l) ((Scales.A x : ℝ) * Scales.a a.Q x * log l.N)) := by
  refine hb (↥P) e.Z e.ρ _ _ e.ψ (fun p => e.ξ p.val) ?_ hp e.coefficients
    (fun p t => s.source_of_raw hx hc (e.short p.val t)) (fun p => e.step p.val)
  rw [tensor, Arch.stack_sq]
  apply sum_congr rfl
  intro p _
  exact congrArg weylNormSq (e.identity p.val)

end Colmez.ChosenBottom.Stage
