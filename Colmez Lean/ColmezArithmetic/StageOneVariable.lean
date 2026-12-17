import ColmezArithmetic.StagePoleEntries
import ColmezArithmetic.TerminalEntryEstimate
import ColmezArithmetic.TerminalHalfClear
import ColmezArithmetic.SeparationLiftOrbit

/-!
# The rank-one terminal hypothesis

There is a single lattice of allowed displacements above the terminal
prime. The multiplier from the auxiliary level is integral in every
reading, so the condition on the rank-one jets uses the original
marked tangent directions.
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
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ)
    (c : ℂ)

local notation "Pₜ" => weightPlaces s.L ι
local notation "dₜ" => halfClear Pₜ l.N

def TerminalDerivatives : Prop :=
  ∀ ι : ℂ ≃+* PadicAlgCl l.N,
    letI : PadicPlace l.N := ⟨complexToCp ι⟩
    OneVariable (p := l.N) (halfClear (weightPlaces s.L ι) l.N) (s.direction M B g σ) c

variable [PadicPlace l.N]

set_option maxHeartbeats 1400000 in
theorem poles_of_derivatives
    (h : OneVariable (p := l.N) dₜ (s.direction M B g σ) c) :
    s.PoleEntries hx l hc ι M B g σ (s.tensorPowers c) := by
  intro r hr z u hu y hy y' hy' j₀ i
  have h₁ := clear_simple hu
  have h₂ : s.auxShift hx l hc z r ∈ localPeriods (Cells x r) l.N dₜ :=
    clear_disjoint (s.factorHalf_split hx l hc)
      (Colmez.Seesaw.zero_auxiliary (s.characters hx l hc).𝔪 (s.terminal_away hx l hc) (z r)) _
  have hκ := (s.diagram hx).lift_weight (s.grid hx).2 (by rw [(s.grid hx).1]; exact hr)
    (s.row_rank hx r) (s.row_rank hx (r + 1))
  let b₀ := s.branch hx l hc
  let C := (s.characters hx l hc).u
  have haux (i : InfinitePlace s.L) : ‖ιₚ (s.auxiliaryScale hx l b₀ i)‖ ≤ 1 :=
    norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) b₀.aux.property
  unfold upperEdge upperKernels
  rw [dite_eq_left hr]
  exact entry_estimate hκ (s.arrow_source hx C r) (s.arrow_target hx C r)
    ((s.levels hx l hc).L r) (s.auxiliaryScale hx l b₀) h haux (halfClear_mem _ _) (add_mem h₁ h₂)
    (v := s.vacuumDatum (s.tensorPowers c r) (u + s.auxShift hx l hc z r)) rfl hy hy' j₀ i

end Colmez.ChosenBottom.Stage
