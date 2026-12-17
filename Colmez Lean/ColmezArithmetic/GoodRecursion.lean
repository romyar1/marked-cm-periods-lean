import ColmezArithmetic.GoodRun
import Mathlib.RingTheory.MvPowerSeries.Expand

/-!
# Iterating the Frobenius predecessor equation
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {I : Type} {R : I → I → ℕ → Prop}
    {H : I → MvPowerSeries I ℂ_[p]}

/-- One equation per marked coordinate. The coordinate logarithm
`X i + H i` has nonlinear part `(b / p) σ(X j + H j)(X^(p^l))`
for a predecessor j and an integral scalar b. The coefficient map
allows a Frobenius twist as well as the identity. -/
def PredecessorLog (R : I → I → ℕ → Prop) (H : I → MvPowerSeries I ℂ_[p]) : Prop :=
  ∀ i, ∃ (j : I) (l : ℕ) (b : valRingCp p) (σ : ℂ_[p] →+* ℂ_[p]),
    0 < l ∧ R j i l ∧ (∀ c, ‖σ c‖ ≤ ‖c‖) ∧
    H i = C ((p : ℂ_[p])⁻¹ * b) *
      expand (p^l) (pow_ne_zero l (Fact.out : p.Prime).ne_zero)
        (MvPowerSeries.map σ (X j + H j))

theorem PredecessorLog.linear (h : PredecessorLog R H) (i j : I) :
    coeff (Finsupp.single i 1) (H j) = 0 := by
  obtain ⟨k,l,b,σ,hl,_,_,he⟩ := h j
  rw [he,coeff_C_mul,coeff_expand_of_not_dvd _ _ _ (i := i),mul_zero]
  rw [Finsupp.single_eq_same,Nat.dvd_one]
  exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt hl.ne').ne'

private theorem lt_multiple {m : I →₀ ℕ} {a : ℕ} (hm : m ≠ 0) (ha : 1 < a) :
    m < a • m := by
  apply lt_of_le_of_ne
  · simpa using nsmul_le_nsmul_left (show 0 ≤ m from zero_le) ha.le
  intro he
  have he' := congrArg Finsupp.degree he
  rw [map_nsmul,smul_eq_mul] at he'
  exact (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff m).not.mpr hm))
    ha).ne he'

private theorem norm_step (b : valRingCp p) : ‖(p : ℂ_[p])⁻¹ * b‖ ≤ (p : ℝ) := by
  rw [norm_mul,norm_inv,norm_p_eq_inv,inv_inv]
  exact mul_le_of_le_one_right (by positivity) (mem_valRingCp.mp b.property)

/-- Iteration of the one-step equations gives both the exact pure
p-power support and a bound by p^u for a chain of u predecessors. -/
theorem PredecessorLog.logShape (h : PredecessorLog R H)
    (hzero : ∀ i, (H i).constantCoeff = 0) : LogShape R H := by
  intro i m
  induction m using WellFoundedLT.induction generalizing i with
  | ind m ih =>
    intro hm
    obtain ⟨j,l,b,σ,hl,hr,hσ,he⟩ := h i
    rw [he,coeff_C_mul] at hm
    obtain ⟨n,_,hn⟩ := support_expand_subset (p^l)
      (pow_ne_zero l (Fact.out : p.Prime).ne_zero) (MvPowerSeries.map σ (X j + H j))
      ((Function.mem_support (x := m)).mpr (right_ne_zero_of_mul hm))
    change p^l • n = m at hn
    subst m
    rw [coeff_expand_smul,coeff_map,map_add,coeff_X] at hm
    by_cases hn : n = Finsupp.single j 1
    · subst n
      refine ⟨j,l,1,.one hl hr,Finsupp.smul_single_one _ _,?_⟩
      rw [he,coeff_C_mul,coeff_expand_smul,coeff_map,map_add,coeff_X,ite_eq_left rfl,
        h.linear,add_zero,map_one,mul_one,pow_one]
      exact norm_step b
    rw [ite_eq_right hn,zero_add] at hm
    have hnz : coeff n (H j) ≠ 0 := by
      intro hz
      rw [hz,map_zero,mul_zero] at hm
      exact hm rfl
    have hn₀ : n ≠ 0 := by
      intro he'
      rw [he',coeff_zero_eq_constantCoeff_apply,hzero] at hnz
      exact hnz rfl
    obtain ⟨k,d,u,hk,hnd,hb⟩ := ih n
      (lt_multiple hn₀ (one_lt_pow₀ (Fact.out : p.Prime).one_lt hl.ne')) j hnz
    refine ⟨k,d+l,u+1,.next hk hl hr,?_,?_⟩
    · rw [hnd,Finsupp.smul_single',pow_add,mul_comm]
    rw [he,coeff_C_mul,coeff_expand_smul,coeff_map,map_add,coeff_X,ite_eq_right hn,
      zero_add,norm_mul,pow_succ']
    exact mul_le_mul (norm_step b) ((hσ _).trans hb) (norm_nonneg _) (by positivity)

end Colmez.Local.Good
