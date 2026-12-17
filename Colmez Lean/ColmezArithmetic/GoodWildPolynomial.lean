import ColmezArithmetic.GoodWildLift

/-!
# Companion coefficients from equal-norm roots
-/

noncomputable section
namespace Colmez.Local.Good

open Polynomial Finset

variable {K J : Type} [NormedField K] [IsUltrametricDist K]
    {r : ℝ} {α : J → K}

/-- Absolute values of the coefficients of a companion polynomial
when all its roots have the same norm. The constant term attains
its bound, including for an empty set of roots. -/
theorem companion_norm (hr : 0 ≤ r) (hr' : r ≤ 1) (hα : ∀ j, ‖α j‖ = r)
    (S : Finset J) :
    let Q := ∏ j ∈ S, (X - C (α j))
    ‖Q.coeff 0‖ = r ^ S.card ∧ ∀ k, ‖Q.coeff k‖ ≤ r ^ (S.card - k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty]
    constructor
    · simp
    intro k
    rw [Polynomial.coeff_one]; split <;> simp
  | @insert j S hj ih =>
    dsimp only at ih ⊢
    rw [prod_insert hj,card_insert_of_notMem hj,sub_mul]
    have h₀ : ‖(X * (∏ k ∈ S, (X - C (α k))) -
        C (α j) * ∏ k ∈ S, (X - C (α k))).coeff 0‖ = r ^ (S.card+1) := by
      rw [coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub,norm_neg,norm_mul,hα,ih.1,pow_succ']
    refine ⟨h₀,?_⟩
    rintro (_|n)
    · exact h₀.le
    rw [coeff_sub,coeff_X_mul,coeff_C_mul,sub_eq_add_neg,Nat.succ_sub_succ_eq_sub]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le (ih.2 n)
    rw [norm_neg,norm_mul,hα]
    apply (mul_le_mul_of_nonneg_left (ih.2 (n+1)) hr).trans
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hr hr' (by omega)

omit [IsUltrametricDist K] in
theorem companion_eval {n : ℕ} (a : Fin n → K) {v : K} (hv : ∃ j, a j = v) :
    ∑ j : Fin n, (-(∏ k, (X - C (a k))).coeff j.val) * v ^ j.val = v ^ n := by
  obtain ⟨j,hj⟩ := hv
  subst v
  let Q := ∏ k, (X - C (a k))
  have hq : Q.natDegree = n := by simp [Q]
  have hm : Q.Monic := monic_prod_X_sub_C _ _
  have he : Q.eval (a j) = 0 := by
    unfold Q
    rw [eval_prod]
    exact prod_eq_zero (mem_univ j) (by simp)
  have hl : Q.coeff n = (1 : K) := by simpa only [hq] using hm.coeff_natDegree
  rw [eval_eq_sum_range,hq,sum_range_succ,hl,one_mul] at he
  simp only [neg_mul,Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => Q.coeff k * (a j) ^ k)]
  exact (neg_eq_of_add_eq_zero_right he)

end Colmez.Local.Good
