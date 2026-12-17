import ColmezArithmetic.RankRowCount
import ColmezArithmetic.RankInitialPoint

/-!
# Marked compact coordinates throughout the seesaw

Removing the last coordinate of the definite part leaves the same
width as the preceding definite part plus one full positive block.
The change of coordinates puts the exact distinguished row of the
integrated level last in each definite summand.
-/
noncomputable section
open New New.Space New.Exchange NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x)

abbrev RowWidth (x r : ℕ) := Fin (k x - 1 + (Scales.t x + 1) * r)
abbrev RowIndex (x r : ℕ) := Column (Start (k x) (m x)) (Fin (Scales.t x)) r
abbrev RowSign (x r : ℕ) := rowSign (Fin (Scales.t x)) (RankChain.label (k := k x) (M := m x)) 0 r

def rowCompact : ∀ r, RowWidth x r ⊕ Unit ≃ Rows x r
  | 0 => s.compactOrder hx
  | r+1 =>
    let e : RowWidth x (r+1) ⊕ Unit ≃ Rows x (r+1) := Fintype.equivOfCardEq (by
      have := (k_bounds (by omega : 4 ≤ x)).1
      simp only [RowWidth, Rows, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      rw [Nat.mul_comm (Scales.t x + 1)]
      omega)
    e.trans (Equiv.swap (e (.inr ())) (s.distinguishedRow hx (r+1)))

theorem rowCompact_last (r : ℕ) :
    s.rowCompact hx r (.inr ()) = s.distinguishedRow hx r := by
  cases r with
  | zero => exact s.compactOrder_last hx
  | succ r => simp [rowCompact]

def rowOrder (r : ℕ) (hr : r ≤ m x - 1) :
    Rows x r ⊕ Fin (m x - 1 - r) ≃ RowIndex x r :=
  Fintype.equivOfCardEq (by
    have := (k_bounds (le_trans (by decide : 4 ≤ 8) hx)).1
    have := m_pos x
    rw [Fintype.card_sum, column_card, start_card]
    simp only [Rows, Fintype.card_fin, Nat.mul_add, Nat.mul_one]
    omega)

theorem row_count_eq (r : ℕ) :
    negCount (RowSign x r) = (m x - 1 - r + 1) / 2 := by
  rw [lower_count]
  have := m_pos x
  omega

end Colmez.ChosenBottom.Stage
