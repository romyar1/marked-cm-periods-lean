import ColmezArithmetic.StageThetaMoves
import ColmezArithmetic.TerminalOrderedVacua

/-!
# The geometric pair equals the glued lift

Every summand has the same two character values. The two actions
of the middle basis are inverse to one another.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange NumberField SharedLean.CM Matrix
open scoped Classical TensorProduct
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

private theorem cancel_middle {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (g : G)
    (A : Module.End ℂ W) (B : V →ₗ[ℂ] W) (c d : ℂ) (v : V) :
    c • A (B (ρ g (d • ρ g⁻¹ v))) = (c*d) • A (B v) := by
  rw [map_smul,ρ.self_inv_apply,map_smul,map_smul,smul_smul]

def vacuumPair (r : ℕ) : s.PairData r :=
  translatedPair (iₜ (2*r)) (iₜ (2*r+1)) (iₜ (2*r+2)) (d (2*r)) (d (2*r+1)) Sₜ l.N

local notation "Uₜ" => s.unshifted hx l hc ι M B g σ d
local notation "L₀" => s.terminalEdges hx l ι iₜ gₜ Lₜ

set_option maxHeartbeats 1250000 in
theorem residue_pair (r : ℕ) (hr : r < m x / 2)
    (y : Xₜ (2*r+1) ⊕ Unit → Pₜ → ZMod l.N) (φ : s.UpperAt hx r) :
    Uₜ (2*r+1) (fun A => Λ.charDatum y ((Λ.diagN (Xₜ (2*r+2)) (Pₜ \ Sₜ)).val * A))
      (Uₜ (2*r) (fun A => Λ.lastColDatum y (A * (Λ.diagN (Xₜ (2*r)) Sₜ).val)) φ) =
    s.pairingScalar hx l hc ι Xₜ r • (πₜ (2*r+2)).ρ Λ.diagNInv
      (Lₜ (2*r+1) (Λ.charDatum y) (Lₜ (2*r) (Λ.lastColDatum y) φ)) := by
  rw [s.second_edge hx l hc ι M B g σ d (2*r+1) (by omega),
    s.first_edge hx l hc ι M B g σ d (2*r) (by omega)]
  exact cancel_middle (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist (2*r+1)))
    (gₜ (2*r+1)) ((πₜ (2*r+2)).ρ Λ.diagNInv) (Lₜ (2*r+1) (Λ.charDatum y)) _ _ _

seal Finset.univ in
set_option maxHeartbeats 1500000 in
theorem vacuum_pair (r : ℕ) (hr : r < m x / 2) :
    s.applyPair hx l hc M B g σ r (s.vacuumPair hx l hc d r) =
      gluedLift πₜ L₀ (s.pairingScalar hx l hc ι Xₜ) r := by
  have h₁ : 2*r < m x := by omega
  have h₂ : 2*r+1 < m x := by omega
  apply LinearMap.ext
  intro φ
  rw [vacuumPair,translatedPair_eq (P := Pₜ) _ _ _ _ _ (s.factorHalf_split hx l hc)]
  simp only [map_sum, LinearMap.sum_apply,gluedLift,LinearMap.comp_apply,LinearMap.smul_apply,
    Finset.smul_sum,terminalEdges,ite_eq_left h₁,ite_eq_left h₂]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact s.residue_pair hx l hc ι M B g σ d r hr y φ

end Colmez.ChosenBottom.Stage
