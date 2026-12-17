import ColmezArithmetic.TerminalUp
import ColmezArithmetic.TerminalLevel
import ColmezArithmetic.RankRowOrder
import ColmezArithmetic.StageCharacter

/-!
# The terminal operator on the actual initial space

Use the same ordered coordinates as in the rank argument, at all ranks.
The weight half and the half determined by the norm generator play
different roles in the basis of the marked lattice.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Gf NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]

abbrev factorHalf := RankScalar.places l.N (s.branch hx l hc).z

theorem factorHalf_split : IsSplitLevel (s.factorHalf hx l hc) l.N :=
  factor_split l.terminal.stageSplit (s.branch hx l hc).norm

def markedBasis (r : ℕ) : Gf s.L (Rows x r) :=
  Terminal.basis (P := weightPlaces s.L ι) (s.rowCompact hx r) (s.factorHalf hx l hc)

theorem level_row (r : ℕ) (k : Gf s.L (Rows x r)) (hk : k ∈ (s.levels hx l hc).L r) :
    k ∈ stdLevel s.L (Rows x r) ∧
      MarkedRow (s.factorHalf hx l hc) (s.rowCompact hx r (.inr ())) k := by
  rw [rowCompact_last]
  exact ⟨hk.1.1, ((rowLevel_iff _ l.terminal.stageSplit (s.branch hx l hc).norm
    (aux := (s.branch hx l hc).aux)).mp hk).2⟩

theorem row_level (r : ℕ) (k : Gf s.L (Rows x r))
    (hk : k ∈ supportedOn (Rows x r) (weightPlaces s.L ι))
    (hi : k ∈ stdLevel s.L (Rows x r))
    (hr : MarkedRow (s.factorHalf hx l hc) (s.rowCompact hx r (.inr ())) k) :
    k ∈ (s.levels hx l hc).L r := by
  rw [rowCompact_last] at hr
  exact rowLevel_local _ l.terminal.stageSplit (s.branch hx l hc).norm
    (s.aux_away_terminal l _ (s.branch hx l hc).aux_norm) hk hi hr

abbrev markedRep := s.rowRep hx l ι (s.rowCompact hx) (s.markedBasis hx l hc ι)

variable [WeilData s.L]

set_option maxHeartbeats 900000 in
theorem up_level (φ : s.Source hx l hc) :
    upOperator (s.markedRep hx l hc ι 0) φ.val ∈ s.Source hx l hc := by
  let := s.factorHalf_split hx l hc
  exact up_preserves (s.rowCompact hx 0) (s.level_row hx l hc 0)
    (s.row_level hx l hc ι 0) φ.prop

def sourceUp : Module.End ℂ (s.Source hx l hc) :=
  (upOperator (s.markedRep hx l hc ι 0)).restrict (fun φ hφ => s.up_level hx l hc ι ⟨φ,hφ⟩)

set_option maxHeartbeats 650000 in
theorem sourceUp_pow (r : ℕ) (φ : s.Source hx l hc) :
    ((s.sourceUp hx l hc ι ^ r) φ).val = (upOperator (s.markedRep hx l hc ι 0) ^ r) φ.val := by
  rw [sourceUp,Module.End.pow_restrict]
  rfl

end Colmez.ChosenBottom.Stage
