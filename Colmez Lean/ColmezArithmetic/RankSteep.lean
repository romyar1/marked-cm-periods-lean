import ColmezArithmetic.RankSteepHead
import ColmezArithmetic.RankWeightMinors
import New.Appendix.DiscreteSeries.SteepParameters

/-!
# Steepness of the alternating list

On the tail the correction from roots is bounded by the rank. The
successive parameters differ by twice the separation, so the corrected
weights are strictly decreasing and lie in the required interval.
-/

noncomputable section
open New New.Exchange New.DiscreteSeries Fintype
open scoped Classical

namespace Colmez.RankChain

variable {k m o H g : ℕ} (hg : (startParam k m o H).HasGap g)
include hg

theorem tail_error (i : Fin m) :
    |(startParam k m o H).lowestKType (.inr i) + (↑(o + (2*i.val+2)*H) : ℤ)| ≤
      (↑(k-1+m) : ℤ) := by
  have h := two_mul_lowestKType hg (.inr i)
  have ha := abs_twoRho_le (fun a b ↦ startSign k m a ≠ startSign k m b) (.inr i)
    (startParam k m o H)
  have hb := abs_twoRho_le (fun a b ↦ startSign k m a = startSign k m b) (.inr i)
    (startParam k m o H)
  rw [start_card] at ha hb
  have he : startParam k m o H (.inr i) = -2 * (↑(o + (2*i.val+2)*H) : ℤ) := rfl
  rw [he] at h
  rw [abs_le] at ha hb ⊢
  omega

theorem steep_initial (ho : k ≤ 2 * o) (hm : Even m) (hH : k - 1 + m < H)
    (hB : (2 * m) * H + (k - 1 + m) ≤ 2 * o) :
    IsSteep (startParam k m o H) (↑(o + H) : ℝ) (Equiv.refl (Start k m)) := by
  refine ⟨fun _ ↦ by simp [startSign, label, originSign], fun _ ↦ rfl,
    initial_head ho hm hg, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hi := abs_le.mp (tail_error hg i)
    have hj := abs_le.mp (tail_error hg j)
    have hs := Nat.mul_le_mul_right H (show 2*i.val+2 + 2 ≤ 2*j.val+2 by omega)
    rw [Nat.add_mul] at hs
    change (startParam k m o H).lowestKType (.inr j) < (startParam k m o H).lowestKType (.inr i)
    omega
  · have hi := abs_le.mp (tail_error hg i)
    have hs := Nat.mul_le_mul_right H (show 2*i.val+2 ≤ 2*m by omega)
    have h₂ := Nat.mul_le_mul_right H (show 2 ≤ 2*i.val+2 by omega)
    have hh : -(3 * (↑(o + H) : ℤ)) ≤ (startParam k m o H).lowestKType (.inr i) ∧
        (startParam k m o H).lowestKType (.inr i) ≤ -(↑(o + H) : ℤ) := by omega
    rw [Set.mem_Icc, neg_mul]
    exact_mod_cast hh

omit hg in
theorem steep_move {ι ι' X : Type} [Fintype ι] [Fintype ι']
    {n : ℕ} {ε : ι → ℤˣ} {l : HCParam ε} {B : ℝ} {a : X ⊕ Fin n ≃ ι}
    (h : IsSteep l B a) (e : ι ≃ ι') :
    IsSteep (toHCParam (ε ∘ e.symm) (l ∘ e.symm)) B (a.trans e) := by
  constructor
  · simpa only [Equiv.trans_apply, Function.comp_apply, Equiv.symm_apply_apply] using h.sign_inl
  · simpa only [Equiv.trans_apply, Function.comp_apply, Equiv.symm_apply_apply] using h.sign_inr
  · simpa only [Relabel.lowest, Equiv.trans_apply, Function.comp_apply, Equiv.symm_apply_apply]
      using h.weight_eq_zero
  · simpa only [Relabel.lowest, Equiv.trans_apply, Function.comp_apply, Equiv.symm_apply_apply]
      using h.weight_strictAnti
  · simpa only [Relabel.lowest, Equiv.trans_apply, Function.comp_apply, Equiv.symm_apply_apply]
      using h.weight_mem

end Colmez.RankChain
