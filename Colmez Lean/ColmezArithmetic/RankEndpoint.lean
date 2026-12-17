import ColmezArithmetic.RankOutputList
import ColmezArithmetic.RankRename
import ColmezArithmetic.StageLower
import ColmezArithmetic.StageShort

/-!
# Faithful compact realization at the marked endpoint

The last parameter of the actual lower triangle is the weight of the
upper diagram after restriction, with the same determinant twist.
The compact realization followed by a simultaneous renaming of the
finite group and Weyl coordinates yields the required space of
functions on the stage's terminal points.
-/

noncomputable section

open New New.Space NumberField SharedLean.CM Fintype
open scoped Classical

namespace Colmez.ChosenBottom.Stage
open Scales RankChain

abbrev LastColumn (x : ℕ) := Column (Start (k x) (m x)) (Fin (Scales.t x)) (m x)

def endpointRows (r : ℕ) (hr : 8 ≤ r) : LastColumn r ≃ EndRows r :=
  equivOfCardEq (by
    have hk := (k_bounds (le_trans (by decide : 4 ≤ 8) hr)).1
    rw [column_card, start_card, card_fin, card_fin, rankMax, Nat.mul_add, Nat.mul_one]
    omega)

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x)

variable [WeilData s.L] (Y : s.Lower)

private abbrev model := RankChain.marked Y (o a.Q x) (R x ^ 8)

theorem endpoint_standard (hs : (Y (m x)).IsStd) :
    ((s.model Y).space 0 (m x)).IsStd := by
  rw [model, RankChain.marked, fromRow_space]
  exact hs

theorem endpoint_parameter (ha : ArchSize a.Q x) :
    IsHCParam (s.diagram hx).output (s.diagram hx).twist ((s.model Y).param 0 (m x)) := by
  rw [model, RankChain.marked, fromRow_param]
  have ht : card (Fin (Scales.t x)) + 1 = 2 * (s.diagram hx).V := by
    rw [card_fin]; exact (half_ranks hx).2.symm
  have hg := ha.lower_gap
  have hH : card (Fin (Scales.t x)) < R x ^ 8 := by omega
  exact output_parameter (s.diagram hx) (s.grid hx).2 (half_ranks hx).1.symm (s.grid hx).1.symm
    ht (even_iff_two_dvd.mpr ⟨_, (half_edges hx).1.symm⟩) ha.lower_offset hH

/-- Compact endpoint, with the point and coordinate identifications
implemented by the same row equivalence. -/
def endpoint (ha : ArchSize a.Q x) (hs : (Y (m x)).IsStd) :
    (s.model Y).Forms 0 (m x) →ₗ[ℂ] (s.Points → s.Output hx → ℂ) :=
  let := s.endpoint_standard Y hs
  (readForm (endpointRows x hx)).comp
    (((s.model Y).space 0 (m x)).toAlgForm (s.endpoint_parameter hx Y ha)).toLinearMap

theorem endpoint_injective (ha : ArchSize a.Q x) (hs : (Y (m x)).IsStd) :
    Function.Injective (s.endpoint hx Y ha hs) := by
  let := s.endpoint_standard Y hs
  exact (readForm_injective (endpointRows x hx)).comp
    (((s.model Y).space 0 (m x)).toAlgForm (s.endpoint_parameter hx Y ha)).injective

end Colmez.ChosenBottom.Stage
