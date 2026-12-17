import ColmezArithmetic.StageOneVariable
import ColmezArithmetic.LocalEdgeSpan
import ColmezArithmetic.StageFamilyShape

/-!
# Local entries of a translated vacuum away from the terminal prime

Use the adjoint of the auxiliary multiplier for the local period
condition, and the multiplier itself on the tangent directions.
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

def localClear : 𝔸f s.L :=
  algebraMap s.L (𝔸f s.L) (star ((s.branch hx l hc).aux : s.L))

theorem localClear_mem : s.localClear hx l hc ∈ Ô s.L := by
  exact algebraMap_mem_Ô.mpr ((star (s.branch hx l hc).aux : 𝓞 s.L).property)

variable [WeilData s.L] (p : ℕ) (t : InfinitePlace s.L → ℂ) (c : ℂ)

def localValues (r : ℕ) : Set ℂ :=
  Local.edgeValues (Rows x (r+1)) (Rows x r) (s.diagram hx).input p (s.localClear hx l hc)
    (fun i => s.auxiliaryScale hx l (s.branch hx l hc) i * t i) c

variable [Fact p.Prime] [PadicPlace p]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ)

local notation "Kₜ" => s.upperEdge hx l hc M B g σ

set_option maxHeartbeats 1500000 in
theorem local_vacuum (δ : s.Displacements) (r : ℕ) (hr : r < m x)
    (hδ : δ r ∈ localPeriods (Cells x r) p (s.localClear hx l hc)) :
    LiftSum.SpanEntries (p := p) Kₜ (s.localValues hx l hc p (s.direction M B g σ) c)
      r (s.vacua (s.tensorPowers c) δ r) := by
  intro y hy y' hy' j₀ i
  have hκ := (s.diagram hx).lift_weight (s.grid hx).2 (by rw [(s.grid hx).1]; exact hr)
    (s.row_rank hx r) (s.row_rank hx (r + 1))
  let C := (s.characters hx l hc).u
  unfold upperEdge upperKernels
  rw [dite_eq_left hr]
  exact Local.entry_in_span (c := c) hκ (s.arrow_source hx C r) (s.arrow_target hx C r)
    ((s.levels hx l hc).L r) (s.localClear_mem hx l hc) hδ
    (v := s.vacua (s.tensorPowers c) δ r) rfl hy hy' j₀ i

end Colmez.ChosenBottom.Stage
