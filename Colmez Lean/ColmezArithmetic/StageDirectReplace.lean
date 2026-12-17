import ColmezArithmetic.StageDirectPath
import ColmezArithmetic.TerminalFixedMap
import ColmezArithmetic.TerminalPairCut

/-!
# Replacing the common glued factor by the direct datum

This replacement is a single linear map on the whole finite tensor.
It is independent of the translation, the coefficients and the
class representatives.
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



def replaceEdge (j : ℕ) : Module.End ℂ (s.EdgeData j) :=
  (Kₜ j).ω (gₜ j, gₜ (j+1)) ∘ₗ Λ.edgeOp (relabel (iₜ j) (iₜ (j+1)) directDatum)

local notation "Aₜ" => s.replaceEdge hx l hc ι M B g σ

set_option maxHeartbeats 1150000 in
theorem replace_project (j : ℕ) (v : s.EdgeData j) :
    Aₜ j (terminalProjection (s.arrowSpace j) Pₜ v) = Aₜ j v := by
  apply congrArg ((Kₜ j).ω (gₜ j, gₜ (j+1)))
  ext1
  exact (s.arrowSpace j).schrodingerOp_projOn v.val

set_option maxHeartbeats 1350000 in
theorem replace_vacuum :
    TensorChain.map Aₜ (s.diagram hx).m (s.translatedTensor hx l hc d) =
      TensorChain.pure (s.directEdge hx l hc ι M B g σ d) (s.diagram hx).m := by
  refine map_to_pure (S := s.EdgeData) (s.pairingLength hx) (s.vacuumPair hx l hc d)
    Aₜ _ ?_
  intro j _
  exact replace_pair (P := Pₜ) (iₜ (2*j)) (iₜ (2*j+1)) (iₜ (2*j+2)) (d (2*j)) (d (2*j+1))
    (s.factorHalf_split hx l hc) (Aₜ (2*j)) (Aₜ (2*j+1))
    (s.replace_project hx l hc ι M B g σ (2*j)) (s.replace_project hx l hc ι M B g σ (2*j+1))

variable {Z : Type} [Fintype Z] (w : Z → ℂ) (D₀ : Z → ∀ r, (s.arrowSpace r).finitePart)

set_option maxHeartbeats 1100000 in
theorem replace_sum :
    TensorChain.map Aₜ (s.diagram hx).m (s.translatedSum hx l hc w D₀) =
      LiftSum.weighted (s.diagram hx).m w (fun z => s.directEdge hx l hc ι M B g σ (D₀ z)) := by
  simp only [translatedSum, LiftSum.weighted, map_sum, map_smul,
    s.replace_vacuum hx l hc ι M B g σ]

end Colmez.ChosenBottom.Stage
