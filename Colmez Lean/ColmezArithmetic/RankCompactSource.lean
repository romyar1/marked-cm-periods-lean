import Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms

/-!
# The compact weight in the real Bessel construction

Only heights strictly less than the rank contribute. For a diagram
supported at height one in that range, the lowest type has at most
one nonzero weight and its Harish-Chandra parameter has a uniform
absolute bound.
-/

noncomputable section
open New Fintype Finset
open scoped Classical

namespace Colmez.RankChain

theorem compact_source {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    {w : ℕ → ℕ} {u : Unit → ι → ℤ} {L : ℕ}
    (hu : IsHCParam (fun _ ↦ w) 0 u) (hX : Fintype.card X + 1 = Fintype.card ι)
    (hr : 2 ≤ Fintype.card ι) (hw : ∀ h < Fintype.card ι, h ≠ 1 → w h = 0)
    (hL : 2 * w 1 + Fintype.card ι ≤ L) :
    ∃ τ : X ⊕ Unit ≃ ι, (∀ j : ι, (toHCParam 1 (u ())).lowestKType j =
      if j = τ (Sum.inr ()) then (w 1 : ℤ) else 0) ∧
      ∀ j : ι, |u () j| ≤ (L : ℤ) := by
  obtain ⟨i,hi,hc,-⟩ := hu.exists_decreasingPosition_eq () (q := 0) (by omega)
  let e : X ⊕ Unit ≃ ι := Fintype.equivOfCardEq (by rw [card_sum, card_unit, hX])
  let τ := e.trans (Equiv.swap (e (Sum.inr ())) i)
  have ht : τ (Sum.inr ()) = i := Equiv.swap_apply_left _ _
  have hcol (p : ℕ) :
      ∑ h ∈ Ioo p (Fintype.card ι), w h = if p = 0 then w 1 else 0 := by
    rw [sum_eq_ite 1]
    · have h : 1 ∈ Ioo p (Fintype.card ι) ↔ p = 0 := by rw [mem_Ioo]; omega
      simp only [h]
    · exact fun q hq hne ↦ hw q (mem_Ioo.mp hq).2 hne
  refine ⟨τ,fun j ↦ ?_,fun j ↦ ?_⟩
  · have hp : decreasingPosition (u ()) j = 0 ↔ j = i := by
      refine ⟨fun hj ↦ hu.injective () ?_, fun hj ↦ hj.symm ▸ hi⟩
      rw [hu.eq_hcParameter () j, hj, hc]
    rw [ht, hu.lowestKType_eq, diagramWeight_apply, rankAt, hcol]
    simp [hp]
  · have hp := card_lt_add_card_gt_add_one (hu ()).1 j
    rw [hu.eq_hcParameter () j, hcParameter, diagramWeight_apply, hcol, Pi.zero_apply]
    unfold decreasingPosition
    rw [abs_le]
    split_ifs <;> omega

end Colmez.RankChain
