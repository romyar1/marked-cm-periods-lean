import ColmezArithmetic.GoodLeading

/-!
# The degree of a nonintegral factor

The residue field of O_{C_p} is infinite. Consequently scalar
additivity already forces the binomial criterion, by evaluating
the polynomial (X+1)^d − X^d − 1 at every residue class.
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixCongruence MatrixFactors IsLocalRing Finset

variable {p : ℕ} [hp : Fact p.Prime]

theorem degree_power {k : Type} [Field k] [Infinite k] [CharP k p] {d : ℕ}
    (hd : 0 < d) (h : ∀ x : k, (x + 1) ^ d = x ^ d + 1) : ∃ m, d = p ^ m := by
  have he : (Polynomial.X + 1 : Polynomial k) ^ d = Polynomial.X ^ d + 1 := by
    apply Polynomial.funext
    intro x
    simp [h]
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hd ?_⟩
  intro i hi
  have hi' := mem_Icc.mp hi
  have he' := congrArg (fun f : Polynomial k => f.coeff i) he
  rw [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_one, ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at he'
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff k p _).mp he')

open PowerSeries

variable {F : PowerSeries ℂ_[p]} {r n : ℕ}

theorem reduction_identity (h₀ : coeff 0 F = 1) (hn : 0 < n)
    (ha : PowerAdditive (valRingCp p) F r) (hl : Below (valRingCp p) F n)
    (hbad : coeff n F ∉ valRingCp p) (a : ResidueField (valRingCp p)) :
    (a + 1) ^ (r * n) = a ^ (r * n) + 1 := by
  obtain ⟨x,rfl⟩ := residue_surjective a
  let d := r * n
  let u : valRingCp p := (x + 1) ^ d - (x ^ d + 1)
  have hu : (u : ℂ_[p]) * coeff n F ∈ valRingCp p := by
    have he := compared_error
      (hl.rescale ((valRingCp p).pow_mem x.property r))
      (hl.rescale ((valRingCp p).pow_mem (1 : valRingCp p).property r)) hn
      (by rw [coeff_rescale, pow_zero, one_mul, h₀])
      (by rw [coeff_rescale, pow_zero, one_mul, h₀])
      (by rw [coeff_rescale, pow_zero, one_mul, h₀]) (ha x 1)
    simp only [coeff_rescale, ← pow_mul, Subring.coe_one, one_pow, one_mul] at he
    change (valRingCp p).subtype ((x + 1) ^ (r*n) - (x ^ (r*n) + 1)) * coeff n F ∈ _
    simpa only [map_sub, map_add, map_pow, map_one, Subring.subtype_apply,
      sub_mul, add_mul, one_mul] using he
  have hzero : residue (valRingCp p) u = 0 := by
    by_contra h
    have hu' : IsUnit u := by rw [← residue_ne_zero_iff_isUnit]; exact h
    exact hbad (mem_of_unit_mul hu' hu)
  simpa only [u,d,map_sub,map_add,map_one,map_pow,sub_eq_zero] using hzero

theorem factor_degree (hr : 0 < r) (h₀ : coeff 0 F = 1) (hn : 0 < n)
    (ha : PowerAdditive (valRingCp p) F r) (hl : Below (valRingCp p) F n)
    (hbad : coeff n F ∉ valRingCp p) : ∃ m, r * n = p ^ m := by
  have : IsAlgClosed (ResidueField (valRingCp p)) :=
    ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).of_surjective
      residue_surjective).isAlgClosed
  have := residue_char (p := p)
  exact degree_power (Nat.mul_pos hr hn) (reduction_identity h₀ hn ha hl hbad)

end Colmez.Local.Good
