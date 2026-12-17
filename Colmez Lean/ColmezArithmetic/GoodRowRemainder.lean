import ColmezArithmetic.GoodPolynomialLimit

/-!
# Compressing integral interpolation to the marked row length
-/

noncomputable section
namespace Colmez.Local.Good

open New Polynomial Finset
open scoped Classical

variable {I : Type} {p : ℕ} [Fact p.Prime]

/-- Reduce an integral polynomial modulo the monic row polynomial
before extending coefficients to the completed algebraic closure. -/
theorem row_remainder (S : Finset I) (v : I → valRingCp p) (P : (valRingCp p)[X]) :
    ∃ c : Fin S.card → valRingCp p, ∀ i ∈ S,
      (eval (v i) P).val = ∑ k, (c k : ℂ_[p]) * (v i : ℂ_[p]) ^ k.val := by
  let Q := ∏ i ∈ S, (X - C (v i))
  refine ⟨fun k => (P %ₘ Q).coeff k.val,fun i hi => ?_⟩
  have hq : eval (v i) Q = 0 := by
    rw [show Q = _ from rfl,eval_prod]
    exact prod_eq_zero hi (by simp)
  have hd : Q.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S v
  have hn : Q ≠ 1 := fun he => by rw [he,eval_one] at hq; exact one_ne_zero hq
  have hb : (P %ₘ Q).natDegree < S.card :=
    (natDegree_modByMonic_lt P (monic_prod_X_sub_C v S) hn).trans_eq hd
  have he : eval (v i) P = eval (v i) (P %ₘ Q) := by
    rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hq,zero_mul,sub_zero]
  rw [he,eval_eq_sum_range' hb,← Fin.sum_univ_eq_sum_range]
  exact map_sum (valRingCp p).subtype _ _

end Colmez.Local.Good
