import ColmezArithmetic.GoodOperators

/-!
# Integral character averaging on a single CM factor
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Finset
open scoped Classical

variable {p m : ℕ} [Fact p.Prime] {I T : Type} {u : I → ℂ_[p]} {c : ℂ_[p]}
    {V : MvPowerSeries I ℂ_[p]}

/-- An average over the cyclic unit subgroup of one formal factor.
Start with the first positive power to exclude the complementary
idempotent from all terms in the sum. -/
def characterTerm (u : I → ℂ_[p]) (c : ℂ_[p]) (V : MvPowerSeries I ℂ_[p]) (k : ℕ) :
    MvPowerSeries I ℂ_[p] :=
  C (c⁻¹ ^ (k+1)) * rescale (u ^ (k+1)) V

def characterAverage (m : ℕ) (u : I → ℂ_[p]) (c : ℂ_[p]) (V : MvPowerSeries I ℂ_[p]) :
    MvPowerSeries I ℂ_[p] :=
  C (m : ℂ_[p])⁻¹ * ∑ k ∈ range m, characterTerm u c V k

private theorem rescale_constant (u : I → ℂ_[p]) (c : ℂ_[p]) :
    rescale u (C c : MvPowerSeries I ℂ_[p]) = C c := by
  rw [rescale_eq_subst,subst_C]

theorem average_eigen (hm : 0 < m) (hu : u ^ (m+1) = u) (hc : c ^ m = 1) :
    rescale u (characterAverage m u c V) = C c * characterAverage m u c V := by
  have hn : c ≠ 0 := by
    intro he
    rw [he,zero_pow hm.ne'] at hc
    exact zero_ne_one hc
  have hs (k : ℕ) : rescale u (characterTerm u c V k) = C c * characterTerm u c V (k+1) := by
    rw [characterTerm,characterTerm,map_mul,rescale_constant,rescale_rescale,
      ← pow_succ,← mul_assoc,← map_mul,pow_succ' c⁻¹ (k+1),← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have hp : characterTerm u c V m = characterTerm u c V 0 := by
    rw [characterTerm,characterTerm,hu,pow_succ c⁻¹,inv_pow,hc]
    simp
  have he : ∑ k ∈ range m, characterTerm u c V (k+1) = ∑ k ∈ range m, characterTerm u c V k := by
    apply add_right_cancel (b := characterTerm u c V 0)
    rw [← sum_range_succ',sum_range_succ,hp]
  rw [characterAverage,map_mul,rescale_constant,map_sum]
  simp_rw [hs]
  rw [← Finset.mul_sum,he,mul_left_comm]

theorem average_origin (hv : V.constantCoeff = 0) :
    (characterAverage m u c V).constantCoeff = 0 := by
  simp [characterAverage,characterTerm,hv]

variable [Fintype I] [Fintype T] {P : Parameters I T p}

theorem average_smooth (hm : 0 < m) (hm' : p.Coprime m) (hc : c ^ m = 1)
    (hu : SmoothAction P u) (hv : V ∈ P.base.ring) :
    characterAverage m u c V ∈ P.base.ring := by
  have hci : ‖c⁻¹‖ ≤ 1 := by
    by_contra! h
    have h' := one_lt_pow₀ h hm.ne'
    rw [← norm_pow,inv_pow,hc,inv_one,norm_one] at h'
    exact (lt_irrefl _) h'
  refine P.base.ring.mul_mem (constant P.u P.zero ?_) (P.base.ring.sum_mem fun k _ => ?_)
  · rw [norm_inv,hm'.norm_natCast_eq_one ℂ_[p],inv_one]
  have hk : ‖c⁻¹ ^ (k+1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hci
  exact P.base.ring.mul_mem (constant P.u P.zero hk) (hu.iterate _ hv)

omit [Fintype I] in
theorem average_linear (hm : 0 < m) (hu : u ^ (m+1) = u) (hc : c ^ m = 1) (i : I) :
    coeff (Finsupp.single i 1) (characterAverage m u c V) =
      if u i = c then coeff (Finsupp.single i 1) V else 0 := by
  classical
  split
  next he =>
    have hn : c ≠ 0 := by
      intro h
      rw [h,zero_pow hm.ne'] at hc
      exact zero_ne_one hc
    have hk (k : ℕ) : coeff (Finsupp.single i 1) (characterTerm u c V k) =
        coeff (Finsupp.single i 1) V := by
      rw [characterTerm,coeff_C_mul,coeff_rescale,Finsupp.prod_single_index
        (h := fun j n => (u ^ (k+1)) j ^ n) (pow_zero _),pow_one,Pi.pow_apply,he,
        ← mul_assoc,← mul_pow,inv_mul_cancel₀ hn,one_pow,one_mul]
    have hne : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [characterAverage,coeff_C_mul,map_sum]
    simp only [hk,sum_const,card_range,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hne _
  next hne =>
    have h := congrArg (coeff (Finsupp.single i 1)) (average_eigen (V := V) hm hu hc)
    rw [coeff_rescale,Finsupp.prod_single_index
      (h := fun j n => u j ^ n) (pow_zero _),pow_one,coeff_C_mul] at h
    by_contra hn
    exact hne (mul_right_cancel₀ hn h)

end Colmez.Local.Good
