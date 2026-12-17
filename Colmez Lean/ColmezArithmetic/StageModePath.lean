import ColmezArithmetic.StageColumnMode
import ColmezArithmetic.TerminalPathMap
import ColmezArithmetic.StageAdelicRead

/-!
# The path functional and its values on modes

The path functional acts after moving the source by the prescribed
power of the marked operator. Its inputs are tensors on the original
matrix spaces. The final block is evaluated in its adapted gauge.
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

def pathFunctional (q : s.DirectTuples hx l hc) :
    TensorChain s.EdgeData nₜ →ₗ[ℂ] (s.Input hx (s.diagram hx).m → ℂ) :=
  (s.carryValue hx).comp (LiftSum.pathMap Kₜ (s.afterUp hx l hc ι φ).val
    (LiftSum.points q (s.terminalPoints hx p)) nₜ)

def lastAction : Module.End (PadicAlgCl l.N) (s.Input hx (s.diagram hx).m → PadicAlgCl l.N) :=
  mulVecLin (weylRep (s.diagram hx).input (s.diagram hx).twist (s.lastGauge hx l hc ι))

variable {Z : Type} [Fintype Z] (w : Z → ℂ) (D₀ : Z → ∀ r, (s.arrowSpace r).finitePart)
    (χ : AddChar (Fin s.f → ZMod l.N) ℂ)

def modeValue (q : s.DirectTuples hx l hc) (y : s.ModeList l) :=
  s.lastAction hx l hc ι (ι ∘ s.carryValue hx
    (LiftSum.path Kₜ (s.modeChain hx l hc ι M B g σ d χ y) (s.afterUp hx l hc ι φ).val
      (LiftSum.points q (s.terminalPoints hx p)) nₜ))

set_option maxHeartbeats 1300000 in
theorem mode_path (q : s.DirectTuples hx l hc) (y : s.ModeList l) :
    s.lastAction hx l hc ι (ι ∘ s.pathFunctional hx l hc ι M B g σ φ p q
      (TensorChain.pure (s.modeChain hx l hc ι M B g σ d χ y) nₜ)) =
    s.modeValue hx l hc ι M B g σ d φ p χ q y := by
  rw [pathFunctional, LinearMap.comp_apply, LiftSum.pathMap_pure]
  rfl

set_option maxHeartbeats 1550000 in
theorem expanded_raw (h : s.DirectFixed hx l hc ι M B g σ w D₀) :
    s.rawRead hx l hc ι M B g σ w D₀ φ p (s.lastGauge hx l hc ι) =
      s.lastAction hx l hc ι (ι ∘ ∑ t : s.DirectTuples hx l hc × Z,
        w t.2 • s.pathFunctional hx l hc ι M B g σ φ p t.1
          (TensorChain.pure (s.directEdge hx l hc ι M B g σ (D₀ t.2)) nₜ)) := by
  rw [rawRead,s.direct_expansion hx l hc ι M B g σ w D₀ φ p h, Fintype.sum_prod_type]
  simp only [pathFunctional,LinearMap.comp_apply,LiftSum.pathMap_pure]
  rfl

end Colmez.ChosenBottom.Stage
