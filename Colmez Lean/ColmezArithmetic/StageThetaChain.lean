import ColmezArithmetic.StageThetaPair
import ColmezArithmetic.TerminalChain
import ColmezArithmetic.StageThetaFamily

/-!
# The full translated chain and its evaluation at the final rank

The equality for tensors is over the complex numbers. The choice of
p-adic embedding enters only in the subsequent comparison of values.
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

omit [WeilData s.L] in
theorem pairingLength : 2 * (m x / 2) = (s.diagram hx).m :=
  (half_edges hx).1.trans (s.grid hx).1.symm

def translatedTensor : s.ChainData hx :=
  regroup (S := s.EdgeData) (fun _ : Unit => s.vacuumPair hx l hc d) (s.pairingLength hx) ()

def carryUpper : s.UpperAt hx (m x / 2) →ₗ[ℂ] s.UpperForm hx :=
  (s.identifyTwist hx).comp (carry (fun r => ↥(s.upperForms hx r)) (s.pairingLength hx))

set_option maxHeartbeats 1350000 in
theorem translated_eval (φ : s.Source hx l hc) :
    s.upperLifted hx l hc M B g σ (s.translatedTensor hx l hc d) φ =
      s.carryUpper hx (s.gluedForms hx l hc ι iₜ gₜ Lₜ φ) := by
  let b₀ := fun r => (Kₜ r).lift
  let L := gluedLift πₜ (s.terminalEdges hx l ι iₜ gₜ Lₜ) (s.pairingScalar hx l hc ι Xₜ)
  exact congrArg (s.identifyTwist hx) (paired_eval (S := s.EdgeData)
    (M := fun r => ↥(s.upperForms hx r)) b₀ (s.vacuumPair hx l hc d) L (s.pairingLength hx)
    (s.vacuum_pair hx l hc ι M B g σ d) φ.val)

variable {Z : Type} [Fintype Z] (w : Z → ℂ) (D₀ : Z → ∀ r, (s.arrowSpace r).finitePart)

def translatedSum : s.ChainData hx :=
  ∑ z, w z • s.translatedTensor hx l hc (D₀ z)

set_option maxHeartbeats 1250000 in
theorem translated_sum (φ : s.Source hx l hc) :
    s.upperLifted hx l hc M B g σ (s.translatedSum hx l hc w D₀) φ =
      s.carryUpper hx (s.gluedTotal hx l hc ι iₜ gₜ M B g σ w D₀ φ) := by
  simp only [translatedSum,gluedTotal,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun z _ => congrArg (fun v => w z • v)
    (s.translated_eval hx l hc ι M B g σ (D₀ z) φ)

end Colmez.ChosenBottom.Stage
