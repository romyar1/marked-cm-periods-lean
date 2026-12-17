import ColmezArithmetic.StageThetaEntry
import ColmezArithmetic.SeparationLiftTensor

/-!
# The terminal direct sum as a single iterated integral

The cutoff in the lift laws only affects steps after the last edge.
The initial argument of the direct chain belongs to the actual level
space by preservation under the marked operator.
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


private theorem prefix_eq {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {f g : ∀ j, V j →ₗ[ℂ] V (j+1)} {n : ℕ} (h : ∀ j < n, f j = g j) (u : V 0) :
    compUpTo f n u = compUpTo g n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [compUpTo_succ_apply,compUpTo_succ_apply,h n n.lt_succ_self,
      ih (fun j hj => h j (by omega))]

def directEdge (r : ℕ) : s.EdgeData r :=
  (Kₜ r).ω (gₜ r, gₜ (r+1))
    (Λ.edgeOp (relabel (iₜ r) (iₜ (r+1)) directDatum) (d r))

def afterUp (φ : s.Source hx l hc) : s.Source hx l hc :=
  (s.sourceUp hx l hc ι ^ (m x / 2)) φ

set_option maxHeartbeats 1400000 in
theorem direct_chain (φ : s.Source hx l hc) :
    s.directForms hx l hc ι iₜ gₜ Lₜ φ =
      LiftSum.chain Kₜ (s.directEdge hx l hc ι M B g σ d) (2 * (m x / 2))
        (s.afterUp hx l hc ι φ).val := by
  unfold afterUp
  rw [s.sourceUp_pow]
  refine prefix_eq (V := fun r ↦ ↥(s.upperForms hx r)) ?_ _
  intro r hr
  rw [(half_edges hx).1] at hr
  simp only [terminalEdges, hr, ↓reduceIte]
  rfl

variable {Z : Type} [Fintype Z] (w : Z → ℂ) (D₀ : Z → ∀ r, (s.arrowSpace r).finitePart)

def directTensor : TensorChain s.EdgeData (2 * (m x / 2)) :=
  LiftSum.weighted (2 * (m x / 2)) w (fun z => s.directEdge hx l hc ι M B g σ (D₀ z))

set_option maxHeartbeats 1400000 in
theorem direct_tensor_eval (φ : s.Source hx l hc) :
    s.directTotal hx l hc ι iₜ gₜ M B g σ w D₀ φ =
      LiftSum.integrated Kₜ (s.directTensor hx l hc ι M B g σ w D₀)
        (s.afterUp hx l hc ι φ).val := by
  simp only [directTotal, directTensor, LiftSum.integrated, LiftSum.weighted,
    map_sum, map_smul, TensorChain.lift_pure]
  exact Finset.sum_congr rfl fun z _ => congrArg (fun u => w z • u)
    (s.direct_chain hx l hc ι M B g σ (D₀ z) φ)

end Colmez.ChosenBottom.Stage
