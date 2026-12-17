import ColmezArithmetic.FixedDiscriminant

/-!
# The exact fixed-prime cost

For an arbitrary number field R the norm of the extra scalar may
be taken to be the smaller of |p| and the square root of |disc R|.
We use the integer multiplicity, with the normalization v_p(p) = 1.
-/

noncomputable section
namespace Colmez.Local.Fixed

open New NumberField
open scoped Classical

variable (R : Type) [Field R] [NumberField R] (p : ℕ) [Fact p.Prime]

def cost : ℝ := max 1 ((multiplicity p (NumberField.discr R).natAbs : ℝ) / 2)

theorem nat_norm (n : ℕ) (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = (p : ℝ) ^ (-(multiplicity p n : ℝ)) := by
  obtain ⟨m,hm⟩ := pow_multiplicity_dvd p n
  have hcop : p.Coprime m := by
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    rintro ⟨a,rfl⟩
    exact pow_succ_multiplicity_not_dvd (p := p) hn
      ⟨a, by rw [pow_succ, mul_assoc]; exact hm⟩
  have he : (n : ℂ_[p]) = (p : ℂ_[p]) ^ multiplicity p n * m := by exact_mod_cast hm
  rw [he, norm_mul, hcop.norm_natCast_eq_one ℂ_[p], mul_one, norm_pow, norm_p_eq_inv,
    inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem sqrt_disc :
    Real.sqrt ‖(NumberField.discr R : ℂ_[p])‖ =
      (p : ℝ) ^ (-((multiplicity p (NumberField.discr R).natAbs : ℝ) / 2)) := by
  have h : ‖(NumberField.discr R : ℂ_[p])‖ = ‖((NumberField.discr R).natAbs : ℂ_[p])‖ := by
    rcases Int.natAbs_eq (NumberField.discr R) with he | he
    · exact congrArg norm (show (NumberField.discr R : ℂ_[p]) =
        ((NumberField.discr R).natAbs : ℂ_[p]) by
          simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℂ_[p])) he)
    · have ht : (NumberField.discr R : ℂ_[p]) = -((NumberField.discr R).natAbs : ℂ_[p]) := by
        exact_mod_cast he
      rw [ht, norm_neg]
  rw [h, nat_norm p _ (Int.natAbs_ne_zero.mpr (discr_ne_zero R)), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem exists_charge :
    ∃ t : ℂ_[p], ‖t‖ = (p : ℝ) ^ (-cost R p) ∧ ‖t‖ ≤ ‖(p : ℂ_[p])‖ ∧
      ‖t‖ ≤ Real.sqrt ‖(NumberField.discr R : ℂ_[p])‖ := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have he : ‖(p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 : ℝ)) := by rw [norm_p_eq_inv, Real.rpow_neg_one]
  let d := (multiplicity p (NumberField.discr R).natAbs : ℝ) / 2
  rcases le_total d 1 with hd | hd
  · exact ⟨p, by rw [cost, max_eq_left hd, he], le_rfl, by
      rw [he, sqrt_disc]; exact Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hd)⟩
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (NumberField.discr R : ℂ_[p]) (by decide : 0 < 2)
  have hnorm : ‖t‖ = Real.sqrt ‖(NumberField.discr R : ℂ_[p])‖ := by
    rw [← ht, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨t, by rw [hnorm, sqrt_disc, cost, max_eq_right hd], by
    rw [hnorm, sqrt_disc,he]; exact Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hd), hnorm.le⟩

end Colmez.Local.Fixed
