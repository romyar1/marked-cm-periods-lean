import ColmezArithmetic.StageDirectPath
import ColmezArithmetic.TerminalColumnMatrix
import ColmezArithmetic.TerminalFourierTensor
import ColmezArithmetic.RankBesselScales
import ColmezArithmetic.SeparationSize

/-!
# Matrix Fourier expansion on the actual upper edges

The rows are numbered by the marked order and the places by a single
bijection for the entire stage. Each column space has the rank of the
target of its edge.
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



abbrev columnRank (x j : ℕ) := k x + (j+1) * (Scales.t x + 1)

include hx in
omit [WeilData s.L] Λ in
theorem columnRank_le (ha : ArchSize a.Q x) (j : ℕ) (hj : j < 2 * (m x / 2)) :
    columnRank x j ≤ b a.Q x := by
  rw [(half_edges hx).1] at hj
  have h := rows_upper hx (Nat.succ_le_of_lt hj)
  rw [Fintype.card_fin] at h
  exact h.trans (ha.bessel_small (by decide))

def numberPlaces : ↥(weightPlaces s.L ι) ≃ Fin s.f :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact weight_card ι l.terminal.stageSplit)

def markedColumn (j : ℕ) : Column l.N s.f (columnRank x j) :=
  endColumn (s.numberPlaces l ι) (iₜ (j+1))

variable (χ : AddChar (Fin s.f → ZMod l.N) ℂ)

def modeEdge (j : ℕ) (y : Column l.N s.f (columnRank x j)) : s.EdgeData j :=
  (Kₜ j).ω (gₜ j, gₜ (j+1))
    (Λ.edgeOp (relabel (iₜ j) (iₜ (j+1)) (matrixMode (s.numberPlaces l ι) (iₜ (j+1)) χ y)) (d j))

set_option maxHeartbeats 1150000 in
theorem edge_fourier (hχ : ∀ v, ∃ z, χ (Pi.single v z) ≠ 1) (j : ℕ) :
    s.directEdge hx l hc ι M B g σ d j =
      ∑ y, frequency χ y (s.markedColumn hx l ι j) • s.modeEdge hx l hc ι M B g σ d χ j y := by
  unfold directEdge modeEdge markedColumn
  rw [direct_fourier (s.numberPlaces l ι) (iₜ (j+1)) χ hχ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

abbrev ModeList := Frequencies l.N s.f (2 * (m x / 2)) (columnRank x)

def modeChain (y : s.ModeList l) :=
  modeFactors (columnRank x) (s.modeEdge hx l hc ι M B g σ d χ) y

set_option maxHeartbeats 1150000 in
theorem chain_fourier (hχ : ∀ v, ∃ z, χ (Pi.single v z) ≠ 1) :
    TensorChain.pure (s.directEdge hx l hc ι M B g σ d) (2 * (m x / 2)) =
      ∑ y : s.ModeList l, (∏ j, frequency χ (y j) (s.markedColumn hx l ι j)) •
        TensorChain.pure (s.modeChain hx l hc ι M B g σ d χ y) (2 * (m x / 2)) :=
  fourier_tensor (columnRank x) χ (s.markedColumn hx l ι) _
    (s.modeEdge hx l hc ι M B g σ d χ) (fun j _ => s.edge_fourier hx l hc ι M B g σ d χ hχ j)

end Colmez.ChosenBottom.Stage
