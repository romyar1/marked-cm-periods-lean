import ColmezArithmetic.StageDirectReplace
import ColmezArithmetic.TerminalDirectAction

/-!
# Joint level invariance of the direct tensor

The operator replacing the common local datum commutes with both
level actions on every edge. The only invariance input is the one for
the original integrated tensor. In particular it includes the source.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange NumberField SharedLean.CM Matrix
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales Terminal RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (d : ∀ r, (s.arrowSpace r).finitePart)

local notation "Pₜ" => weightPlaces s.L ι
local notation "Sₜ" => s.factorHalf hx l hc
local notation "Xₜ" => RowWidth x
local notation "iₜ" => s.rowCompact hx
local notation "gₜ" => s.markedBasis hx l hc ι
local notation "πₜ" => s.markedRep hx l hc ι
local notation "Kₜ" => s.upperEdge hx l hc M B g σ
local notation "Lₜ" => s.thetaEdges hx l hc ι iₜ gₜ M B g σ d




local notation "Aₜ" => s.replaceEdge hx l hc ι M B g σ

set_option maxHeartbeats 1550000 in
theorem replace_commutes (r : ℕ) (hr : r < (s.diagram hx).m)
    (u : (s.levels hx l hc).L r) (v : (s.levels hx l hc).L (r+1)) (d₀ : s.EdgeData r) :
    (Kₜ r).ω (u.val,v.val) (Aₜ r d₀) = Aₜ r ((Kₜ r).ω (u.val,v.val) d₀) := by
  let μ := (s.characters hx l hc).u.μ (o a.Q x) (R x ^ 8) (r+1)
  have hk : (Kₜ r).ω = pairWeilFinite (stdSpace s.L (Rows x r)) (stdSpace s.L (Rows x (r+1)))
      (rankTwist μ (Rows x r)) (rankTwist μ (Rows x (r+1))) := by
    rw [(s.grid hx).1] at hr
    rw [upperEdge,upperKernels,dite_eq_left hr]
    rfl
  simp only [replaceEdge,LinearMap.comp_apply,hk]
  let := s.factorHalf_split hx l hc
  exact direct_action (P := Pₜ) (iₜ r) (iₜ (r+1)) _ _
    (s.level_row hx l hc r) (s.level_row hx l hc (r+1)) u v d₀

variable (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)
    {Z : Type} [Fintype Z] (w : Z → ℂ) (D₀ : Z → ∀ r, (s.arrowSpace r).finitePart)
attribute [local instance] UpperTensor.external

set_option maxHeartbeats 1300000 in
theorem direct_fixed (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w D₀) :
    s.DirectFixed hx l hc ι M B g σ w D₀ := by
  have h : LiftSum.Fixed Kₜ (TensorChain.map Aₜ (s.diagram hx).m
      (s.analyticTensor hx l hc M B g σ c T₀)) :=
    LiftSum.fixed_map Kₜ T₀.fixed Aₜ (s.replace_commutes hx l hc ι M B g σ)
  rw [he,s.replace_sum,← s.pairingLength hx] at h
  exact h

end Colmez.ChosenBottom.Stage
