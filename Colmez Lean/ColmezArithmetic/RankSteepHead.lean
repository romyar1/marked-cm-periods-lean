import ColmezArithmetic.RankSignFrame

/-!
# Cancellation of the initial compact weights

For a positive coordinate above every negative coordinate the
noncompact root sum is exactly the number of negative signs. The
consecutive initial segment cancels the remaining compact root sum.
-/

noncomputable section
open New New.Exchange Finset
open scoped Classical

namespace Colmez.RankChain

theorem head_zero {ι : Type} [Fintype ι] {ε : ι → ℤˣ} {l : HCParam ε} {g : ℕ}
    (hg : l.HasGap g) (i : ι) (hi : ε i = 1) (hb : ∀ j, ε j = -1 → l j < l i)
    (hp : l i = (Fintype.card ι : ℤ) - 1 - 2 * #{j : ι | l i < l j} - 2 * negCount ε) :
    l.lowestKType i = 0 := by
  have hneg : twoRho l (fun a b ↦ ε a ≠ ε b) i = negCount ε := by
    have h₁ : ({j : ι | ε i ≠ ε j ∧ l j < l i} : Finset ι) = ({j : ι | ε j = -1} : Finset ι) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, hi]
      rcases Int.units_eq_one_or (ε j) with hj | hj
      · simp [hj]
      · simp [hj, hb j hj]
    have h₂ : ({j : ι | ε i ≠ ε j ∧ l i < l j} : Finset ι) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, hi, notMem_empty, iff_false]
      rcases Int.units_eq_one_or (ε j) with hj | hj
      · simp [hj]
      · exact fun h ↦ lt_asymm (hb j hj) h.2
    rw [twoRho, h₁, h₂, card_empty, Nat.cast_zero, sub_zero, negCount, Fintype.card_subtype]
  have htot := card_lt_add_card_gt_add_one hg.injective i
  have hμ := two_mul_paramAddRho hg i
  simp only [twoRho, Pi.top_apply, Prop.top_eq_true, true_and] at hμ
  have hLow := two_mul_lowestKType hg i
  rw [hneg] at hLow
  unfold HCParam.lowestKType at hLow ⊢
  omega

variable {k m o H g : ℕ}

abbrev startSign (k m : ℕ) := originSign (label (k := k) (M := m)) 0
abbrev startParam (k m o H : ℕ) := toHCParam (startSign k m) (initial o H)

theorem head_above (h : k ≤ 2 * o) (a : Fin (k-1)) (b : Fin m) :
    startParam k m o H (.inr b) < startParam k m o H (.inl a) := by
  simp only [startParam, toHCParam, initial]
  omega

theorem above_count (h : k ≤ 2 * o) (a : Fin (k-1)) :
    #{j : Start k m | startParam k m o H (.inl a) < startParam k m o H j} = a.val := by
  rw [← Fintype.card_subtype]
  let e : {j : Start k m // startParam k m o H (.inl a) < startParam k m o H j} ≃
      {i : Fin (k-1) // i.val < a.val} :=
    { toFun := fun j ↦ by
        obtain ⟨i,hi⟩ := j
        cases i with
        | inl i =>
          exact ⟨i, by simp only [startParam, toHCParam, initial] at hi; omega⟩
        | inr b => exact False.elim (lt_asymm hi (head_above h a b))
      invFun := fun i ↦ ⟨.inl i.val, by
        simp only [startParam, toHCParam, initial]
        have := i.prop
        omega⟩
      left_inv := by
        rintro ⟨i,hi⟩
        cases i with
        | inl _ => rfl
        | inr b => exact False.elim (lt_asymm hi (head_above h a b))
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin_lt_of_le a.isLt.le)

theorem initial_head (h : k ≤ 2 * o) (hm : Even m) (hg : (startParam k m o H).HasGap g)
    (a : Fin (k-1)) : (startParam k m o H).lowestKType (.inl a) = 0 := by
  refine head_zero hg _ (by simp [startSign, originSign, label]) ?_ ?_
  · rintro (i | b) hi
    · simp [startSign, originSign, label] at hi
    · exact head_above h a b
  · rw [above_count h, initial_count, start_card]
    simp only [startParam, toHCParam, initial]
    rw [Nat.even_iff] at hm
    omega

end Colmez.RankChain
