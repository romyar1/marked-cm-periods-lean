import ColmezArithmetic.StageModeIntegral
import ColmezArithmetic.TerminalPathGauge

/-!
# Integral modes from individual ordinary jets

Before moving the marked basis, it suffices to check the map of one
jet on the ordinary unit balls at arbitrary finite points. The same
check works on every tuple of representatives.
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



local notation "nₜ" => 2 * (m x / 2)
variable (φ : s.Source hx l hc) (p : s.Points)


variable [PadicPlace l.N] (χ : AddChar (Fin s.f → ZMod l.N) ℂ)

def bareMode (r : ℕ) (y : Column l.N s.f (columnRank x r)) : s.EdgeData r :=
  Λ.edgeOp (relabel (iₜ r) (iₜ (r+1)) (matrixMode (s.numberPlaces l ι) (iₜ (r+1)) χ y)) (d r)

def IntegralJets : Prop :=
  ∀ r < m x, ∀ y, LiftSum.UnitJet (N := l.N) Kₜ r (s.bareMode hx l ι d χ r y)

set_option maxHeartbeats 850000 in
theorem afterUp_gauge (hφ : s.Prepared hx l hc ι φ) :
    GaugeLe (p := l.N) (gₜ 0) 1 (s.afterUp hx l hc ι φ).val := by
  rw [afterUp, s.sourceUp_pow]
  exact hφ

set_option maxHeartbeats 1400000 in
theorem jet_path (hφ : s.Prepared hx l hc ι φ) (h : s.IntegralJets hx l hc ι M B g σ d χ)
    (q : s.DirectTuples hx l hc) (y : s.ModeList l) :
    weylGauge (p := l.N) (s.diagram hx).input ((s.diagram hx).sourceTwist nₜ)
      (s.terminalPoints hx p nₜ * gₜ nₜ)
      (LiftSum.path Kₜ (s.modeChain hx l hc ι M B g σ d χ y) (s.afterUp hx l hc ι φ).val
        (LiftSum.points q (s.terminalPoints hx p)) nₜ) ≤ 1 := by
  let f := modeFactors (columnRank x) (s.bareMode hx l ι d χ) y
  have hf (r : ℕ) (hr : r < nₜ) : LiftSum.UnitJet (N := l.N) Kₜ r (f r) := by
    simp only [f, modeFactors, hr, ↓reduceDIte]
    exact h r (hr.trans_eq (half_edges hx).1) _
  have he : s.modeChain hx l hc ι M B g σ d χ y =
      fun r => (Kₜ r).ω (gₜ r,gₜ (r+1)) (f r) := by
    funext r
    by_cases hr : r < nₜ
    · simp only [modeChain, modeFactors, f, hr, ↓reduceDIte]
      rfl
    · simp only [modeChain, modeFactors, f, hr, ↓reduceDIte, map_zero]
  rw [he]
  have ht := LiftSum.path_gauge Kₜ gₜ f (s.afterUp hx l hc ι φ).val
    (s.afterUp_gauge hx l hc ι φ hφ) (LiftSum.points q (s.terminalPoints hx p)) nₜ hf
  have hp : LiftSum.points q (s.terminalPoints hx p) nₜ = s.terminalPoints hx p nₜ := by
    simp [LiftSum.points]
  rw [hp] at ht
  exact ht

end Colmez.ChosenBottom.Stage
