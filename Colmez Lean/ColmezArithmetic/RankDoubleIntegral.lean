import ColmezArithmetic.RankMeanLaws
import ColmezArithmetic.RankUpperTheta
import ColmezArithmetic.SeesawMeanCoefficient

/-!
# The pair integral for the actual arithmetic kernels

The infinite vectors are chosen before the finite tuple and before
the incoming form. At the last edge the outgoing finite argument
is automatically the identity.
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
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (ev : G.Evaluation)
    (i : Fin (m x/2))

local notation "A₀" => G.firstGrade i
local notation "B₁" => G.middleGrade i
local notation "r₀" => 2*i.val
local notation "r₁" => 2*i.val+1
local notation "r₂" => 2*i.val+2

local notation "χ" => pointChar (s := s) (hx := hx) (l := l) (hc := hc)

set_option maxHeartbeats 1800000 in
theorem integral_of_double_lift {Z Q : Type} [Fintype Z] [DecidableEq Z] [Fintype Q] [DecidableEq Q]
    {C : Grading (G.analytic.space (r₂)) (l.N : s.L) Z (m x-1-(r₂))}
    (P : DoubleLiftData (Rows x (r₂)) Q A₀ B₁ C)
    (he : ev i.val = P.finEval) :
    G.IsPairIntegral M B g σ₀ (G.evaluated ev) i C P.embX := by
  intro ξ ζ t
  obtain ⟨u,hu⟩ := G.movedArrow_real ξ (r₀) (ξ (r₁))
  obtain ⟨v,hv⟩ := G.movedArrow_real ξ (r₁) ζ
  obtain ⟨t',ht⟩ := double_coefficient P u v (a := χ (r₀)) (b := χ (r₁))
    (s.upper_is_theta hx l hc M B g σ₀ (r₀) (by omega))
    (s.upper_is_theta hx l hc M B g σ₀ (r₁) (by omega)) t
  refine ⟨t', fun y φ k ↦ ?_⟩
  have hu' := hu y
  rw [ite_eq_left (show r₁ ≤ G.analytic.len by have := G.length_eq; omega)] at hu'
  rw [hu',hv,G.analytic_char,G.analytic_char]
  unfold pairStep evaluated
  erw [he]
  exact ht _ _ φ k

end Colmez.ChosenBottom.Stage.GradedRow
