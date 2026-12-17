import Lib.GroupScheme.Tate.FormalLogarithm

/-!
# Logarithmic coordinates for a formal doubling map
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Tate.FormalInverse

variable {I T K : Type} [Field K] [CharZero K] [Fintype T] [DecidableEq T]
    {D : T → MvPowerSeries T K}

theorem log_of_doubling (hd : ∀ t, (D t).constantCoeff = 0)
    (hj : ∀ t j, coeff (Finsupp.single j 1) (D t) = if j = t then 2 else 0) :
    ∃ W : T → MvPowerSeries T K, (∀ t, (W t).constantCoeff = 0) ∧ jac W = 1 ∧
      ∀ t, (W t).subst D = C 2 * W t := by
  let V := fun t => C (2 : K)⁻¹ * D t
  have hc (n : ℕ) (hn : 2 ≤ n) : (2 : K) ^ n ≠ 2 := by
    have h : (2 : ℕ) ^ n ≠ 2 := by
      simpa using (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < n by omega)).ne'
    exact_mod_cast h
  have hv (t : T) : (V t).constantCoeff = 0 := by simp [V,hd]
  have hjv (t j : T) : coeff (Finsupp.single j 1) (V t) = if j = t then 1 else 0 := by
    unfold V
    rw [coeff_C_mul,hj]
    split <;> simp
  obtain ⟨W,hw,hw₁,he⟩ := Tate.FormalLogarithm.exists_logarithm hc hv hjv
  refine ⟨W,hw,?_,?_⟩
  · ext t j
    simp [jac_apply,hw₁,Matrix.one_apply,eq_comm]
  have h : (fun t => C (2 : K) * V t) = D := by
    funext t
    simp [V,← mul_assoc,← map_mul]
  rwa [h] at he

theorem log_with_tangent (hd : ∀ t, (D t).constantCoeff = 0)
    (hj : ∀ t j, coeff (Finsupp.single j 1) (D t) = if j = t then 2 else 0)
    (V : Matrix I T K) :
    ∃ L : I → MvPowerSeries T K, (∀ i, (L i).constantCoeff = 0) ∧ jac L = V ∧
      ∀ i, (L i).subst D = C 2 * L i := by
  obtain ⟨W,hw,hw₁,he⟩ := log_of_doubling hd hj
  refine ⟨linComb V W,constantCoeff_linComb _ hw,by rw [jac_linComb,hw₁,Matrix.mul_one],?_⟩
  intro i
  rw [subst_linComb (hasSubst_of_constantCoeff_zero hd),funext he]
  simp only [linComb,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Colmez.Local.Good
