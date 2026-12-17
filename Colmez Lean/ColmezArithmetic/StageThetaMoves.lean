import ColmezArithmetic.StageTerminalBasis
import ColmezArithmetic.TerminalMoves
import ColmezArithmetic.RankPairTensor
import ColmezArithmetic.StageThetaGlue

/-!
# The two moves on the canonical basis at every rank
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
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
local notation "μₜ" => Auxiliary.μ (Characters.u (s.characters hx l hc)) (o a.Q x) (R x ^ 8)

private theorem even_width {x : ℕ} (hx : 8 ≤ x) (r : ℕ) : 2 ∣ Fintype.card (Rows x r) := by
  refine ⟨k x / 2 + r * ((Scales.t x + 1) / 2),?_⟩
  rw [Fintype.card_fin, mul_add 2, (half_ranks hx).1, mul_left_comm 2 r, (half_ranks hx).2]

def unshifted (r : ℕ) := bareLift (iₜ r) (iₜ (r+1)) (Kₜ r) (d r) Pₜ

set_option maxHeartbeats 950000 in
theorem first_edge (r : ℕ) (hr : r < m x) (y : Xₜ (r+1) ⊕ Unit → Pₜ → ZMod l.N)
    (φ : s.upperForms hx r) :
    s.unshifted hx l hc ι M B g σ d r (fun A => Λ.lastColDatum y (A * (Λ.diagN (Xₜ r) Sₜ).val)) φ =
      (edgeChar (μₜ (r+1)).baseChange (Fintype.card (Xₜ (r+1) ⊕ Unit))
        (Λ.diagN (Xₜ r) Sₜ) : ℂ) • algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist (r+1))
        (gₜ (r+1))⁻¹ (Lₜ r (Λ.lastColDatum y) φ) := by
  refine column_move (iₜ r) (iₜ (r+1)) (Kₜ r) (d r) Sₜ (μₜ (r+1))
    (even_width hx r) (even_width hx (r+1)) ?_ y φ
  rw [upperEdge,upperKernels,dite_eq_left hr]
  rfl

set_option maxHeartbeats 950000 in
theorem second_edge (r : ℕ) (hr : r < m x) (y : Xₜ r ⊕ Unit → Pₜ → ZMod l.N)
    (φ : s.upperForms hx r) :
    s.unshifted hx l hc ι M B g σ d r (fun A =>
      Λ.charDatum y ((Λ.diagN (Xₜ (r+1)) (Pₜ \ Sₜ)).val * A)) φ =
      (edgeChar (μₜ (r+1)).baseChange (Fintype.card (Xₜ r ⊕ Unit))
        (Λ.diagN (Xₜ (r+1)) (Pₜ \ Sₜ)) : ℂ) •
        (πₜ (r+1)).ρ Λ.diagNInv (Lₜ r (Λ.charDatum y)
          (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist r) (gₜ r) φ)) := by
  refine character_move (iₜ r) (iₜ (r+1)) (Kₜ r) (d r) Sₜ (μₜ (r+1))
    (even_width hx r) (even_width hx (r+1)) ?_ y φ
  rw [upperEdge,upperKernels,dite_eq_left hr]
  rfl

end Colmez.ChosenBottom.Stage
