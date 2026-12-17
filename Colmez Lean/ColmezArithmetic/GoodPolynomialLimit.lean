import ColmezArithmetic.GoodLocalMap

/-!
# Integral interpolation is closed under pointwise limits on a finite set
-/

noncomputable section
namespace Colmez.Local.Good

open New Polynomial Filter Topology Finset
open scoped Classical

variable {I : Type} {p : ℕ} [Fact p.Prime]

/-- Successive divided differences remain integral in the limit.
We remove all indices of the chosen node at once, so the nodes need
neither be distinct nor lie in the fraction field of a discrete ring. -/
theorem polynomial_limit (S : Finset I) (v : I → valRingCp p) (y : I → ℂ_[p])
    (P : ℕ → (valRingCp p)[X])
    (h : ∀ i ∈ S, Tendsto (fun n => ((eval (v i) (P n)).val)) atTop (𝓝 (y i))) :
    ∃ Q : (valRingCp p)[X], ∀ i ∈ S, (eval (v i) Q).val = y i := by
  induction S using Finset.strongInductionOn generalizing y P with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · exact ⟨0,by simp⟩
    have hu : ‖y j‖ ≤ 1 := isClosed_Iic.mem_of_tendsto (h j hj).norm
      (Eventually.of_forall fun n => mem_valRingCp.mp (eval (v j) (P n)).prop)
    let c : valRingCp p := ⟨y j,mem_valRingCp.mpr hu⟩
    have hd (n : ℕ) : ∃ Q : (valRingCp p)[X],
        P n - C (eval (v j) (P n)) = (X - C (v j)) * Q :=
      dvd_iff_isRoot.mpr (by simp [IsRoot])
    choose Q hQ using hd
    let T := S.filter fun i => v i ≠ v j
    have ht : T ⊂ S := ⟨filter_subset _ _,fun he => (mem_filter.mp (he hj)).2 rfl⟩
    let z := fun i => (y i - y j) / ((v i : ℂ_[p]) - v j)
    have hl (i : I) (hi : i ∈ T) :
        Tendsto (fun n => (eval (v i) (Q n)).val) atTop (𝓝 (z i)) := by
      obtain ⟨hi',hne⟩ := mem_filter.mp hi
      have hn : (v i : ℂ_[p]) - v j ≠ 0 := sub_ne_zero.mpr (fun he => hne (Subtype.ext he))
      apply (((h i hi').sub (h j hj)).div_const ((v i : ℂ_[p]) - v j)).congr'
      refine Eventually.of_forall fun n => ?_
      have he := congrArg (eval (v i)) (hQ n)
      rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at he
      rw [div_eq_iff hn,mul_comm]
      exact congrArg Subtype.val he
    obtain ⟨R,hR⟩ := ih T ht z Q hl
    refine ⟨C c + (X - C (v j)) * R,fun i hi => ?_⟩
    rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C,Subring.coe_add,
      Subring.coe_mul]
    change y j + ((v i : ℂ_[p]) - v j) * (eval (v i) R).val = y i
    by_cases he : v i = v j
    · rw [he,sub_self,zero_mul,add_zero]
      exact tendsto_nhds_unique (h j hj) (by simpa only [he] using h i hi)
    have hn : (v i : ℂ_[p]) - v j ≠ 0 := sub_ne_zero.mpr (fun hh => he (Subtype.ext hh))
    rw [hR i (mem_filter.mpr ⟨hi,he⟩)]
    change y j + _ * ((y i - y j) / _) = y i
    rw [mul_div_cancel₀ _ hn,add_sub_cancel]

end Colmez.Local.Good
