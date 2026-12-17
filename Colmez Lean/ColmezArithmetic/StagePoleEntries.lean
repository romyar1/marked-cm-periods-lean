import ColmezArithmetic.TerminalJetEntries
import ColmezArithmetic.TerminalModeVacuum
import ColmezArithmetic.RankGluedTensor
import ColmezArithmetic.SeesawPolePair
import ColmezArithmetic.StageJetPath

/-!
# Single translated matrix entries at the terminal prime

The displacement is the sum of the auxiliary vector and a simple
pole supported on the induced half. All finite moves are integral
and invertible over the terminal prime.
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




open New.stdLattice Colmez.Seesaw

def columnPole (r : ℕ) (y : Column l.N s.f (columnRank x r)) : Cells x r → 𝔸f s.L :=
  modeShift (s.numberPlaces l ι) (iₜ r) (iₜ (r+1)) (iₜ (r+1)) y

omit [WeilData s.L] in
theorem simple_column (r : ℕ) (y : Column l.N s.f (columnRank x r)) (a₀ : Cells x r) :
    (l.N : 𝔸f s.L) * s.columnPole hx l ι r y a₀ ∈ Ô s.L ∧
      star (idem (Pₜ : Set (FinPlace s.L))) * s.columnPole hx l ι r y a₀ =
        s.columnPole hx l ι r y a₀ := by
  simp only [columnPole,modeShift,Function.comp_apply,Pi.star_apply,New.Seesaw.terminalColumn]
  split
  · rw [star_neg,mul_neg,mul_neg,← star_mul',idem_mul_residueOverN]
    refine ⟨neg_mem ?_,rfl⟩
    simpa only [star_mul',star_natCast] using star_mem_Ô (pole_cleared _)
  · simp

variable (c : ℕ → ℂ)
local notation "χₜ" => residueCharacter (N := l.N) (s.numberPlaces l ι)

set_option maxHeartbeats 1250000 in
theorem mode_shifted (z : s.AuxVector) (r : ℕ) (y : Column l.N s.f (columnRank x r)) :
    s.bareMode hx l ι (s.auxVacua hx l hc c z) χₜ r y =
      s.vacuumDatum (c r) (s.columnPole hx l ι r y + s.auxShift hx l hc z r) := by
  rw [bareMode,mode_vacuum,project_halves _ (s.factorHalf_split hx l hc)]
  apply s.projected_vacuum hx l hc c z
  intro b
  rw [terminalIdem,← split_closure (P := Pₜ) (s.factorHalf_split hx l hc)]
  exact mode_supported _ _ _ _ _ _

variable [PadicPlace l.N]

def PoleEntries : Prop :=
  ∀ (r : ℕ), r < m x → ∀ (z : s.AuxVector) (u : Cells x r → 𝔸f s.L),
    (∀ j, (l.N : 𝔸f s.L) * u j ∈ Ô s.L ∧ star (idem (Pₜ : Set (FinPlace s.L))) * u j = u j) →
    LiftSum.IntegralEntries (N := l.N) Kₜ r (s.vacuumDatum (c r) (u + s.auxShift hx l hc z r))

set_option maxHeartbeats 1250000 in
theorem jets_of_poles {Y : ℕ → Type} (z : ∀ i, Y i → s.AuxVector)
    (t : AuxChoice x Y) (h : s.PoleEntries hx l hc ι M B g σ c) :
    s.IntegralJets hx l hc ι M B g σ (s.selectedVacua hx l hc c z t) χₜ := by
  intro r hr y
  apply LiftSum.unit_of_entries
  have hr' : r / 2 < m x / 2 := by have := (half_edges hx).1; omega
  let v := z (r/2) (t ⟨r/2,hr'⟩)
  have he : s.selectedVacua hx l hc c z t r = s.auxVacua hx l hc c v r := by
    rw [selectedVacua,GradedRow.assemble,dite_eq_left hr']
  have hm := s.mode_shifted hx l hc ι c v r y
  unfold bareMode at hm ⊢
  rw [he,hm]
  exact h r hr v _ (s.simple_column hx l ι r y)

end Colmez.ChosenBottom.Stage
