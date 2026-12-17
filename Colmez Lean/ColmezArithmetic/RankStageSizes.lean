import ColmezArithmetic.StageLower
import ColmezArithmetic.RankCompactSource

/-!
# Quantitative bounds for the initial Bessel parameters

The short offset absorbs the entire alternating string. The real
compact type at the source has only the singleton weight, and all its
Harish-Chandra entries are bounded by three times the long weight.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
set_option exponentiation.threshold 500

namespace Colmez
namespace Scales.ArchSize

variable {Q x : ℕ} (h : ArchSize Q x)
include h

theorem string_room : 4 * m x * R x ^ 8 + R x ≤ o Q x := by
  have hx := h.large
  have hR : R x ≤ x ^ 48 :=
    (Nat.le_self_pow (by decide : 8 ≠ 0) (R x)).trans (height_upper (by omega))
  have hM := Nat.mul_le_mul (m_le_x (by omega : 4 ≤ x)) (height_upper (by omega : 8 ≤ x))
  have h₁ : x ^ 48 ≤ x * x ^ 48 := Nat.le_mul_of_pos_left _ h.pos
  have h₂ : 5 * (x * x ^ 48) ≤ x ^ 50 := by
    rw [pow_succ' x 49, pow_succ' x 48]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [mul_assoc]
  exact le_trans (by omega : 4 * (m x * R x ^ 8) + R x ≤ x ^ 50)
    ((Nat.pow_le_pow_right h.pos (by decide : 50 ≤ 400)).trans (h.lower.trans h.short))

theorem string_spacing : R x < R x ^ 8 := by
  have hx := h.large
  have hr := (Nat.le_self_pow (by decide : 5 ≠ 0) x).trans (R_bounds h.pos).1
  simpa only [pow_one] using Nat.pow_lt_pow_right (show 1 < R x by omega) (by decide : 1 < 8)

omit h in
theorem short_le_weight : o Q x ≤ a Q x := by
  rw [← o_mul_Y]
  exact Nat.le_mul_of_pos_right _ (Y_pos x)

end Scales.ArchSize

namespace ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (ha : ArchSize a.Q x)

include ha in
theorem source_real_weight (v : InfinitePlace s.L) (u : Unit → Rows x 0 → ℤ)
    (hu : IsHCParam (fun _ ↦ (s.diagram hx).input v) 0 u) :
    ∃ σ : Fin (k x - 1) ⊕ Unit ≃ Rows x 0,
      (∀ j : Rows x 0, (toHCParam 1 (u ())).lowestKType j =
        if j = σ (.inr ()) then ((s.diagram hx).input v 1 : ℤ) else 0) ∧
      ∀ j : Rows x 0, |u () j| ≤ (↑(3 * Scales.a a.Q x) : ℤ) := by
  have hr : Fintype.card (Rows x 0) = k x := by simp [Rows]
  have hk : (s.diagram hx).k = k x := (half_ranks hx).1
  have hk' := (k_bounds (by omega : 4 ≤ x)).1
  have hw : k x ≤ Scales.a a.Q x := (k_bounds (by omega : 4 ≤ x)).2.trans
    ((Nat.pow_le_pow_right ha.pos (by decide : 6 ≤ 400)).trans ha.weight)
  refine compact_source hu (by rw [Fintype.card_fin, hr]; omega) (by omega) ?_ ?_
  · intro n hn hn'
    rw [(s.diagram hx).source_row v n (by omega), ite_eq_right hn']
  · rw [(s.diagram hx).source_row v 1 (by omega), ite_eq_left rfl]
    change 2 * (if v ∈ s.long then Scales.a a.Q x else 0) + _ ≤ _
    split_ifs <;> omega

end ChosenBottom.Stage
end Colmez
