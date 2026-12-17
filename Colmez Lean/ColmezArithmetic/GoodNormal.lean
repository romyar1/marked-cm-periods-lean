import ColmezArithmetic.GoodCommuting
import ColmezArithmetic.GoodRescale

/-!
# Scaling the source and target of the formal exponential
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed

variable {p : ℕ} [Fact p.Prime] {I T : Type} [Fintype T]
    {A : T → MvPowerSeries I ℂ_[p]} {G W : T → MvPowerSeries T ℂ_[p]}
    {b : I → ℂ_[p]} {v : T → ℂ_[p]} {c : ℂ_[p]}

/-- Lie variables scale by b, and smooth variables by v. -/
def normal (b : I → ℂ_[p]) (v : T → ℂ_[p]) (A : T → MvPowerSeries I ℂ_[p]) (i : T) :=
  C (v i)⁻¹ * rescale b (A i)

omit [Fintype T] in
theorem normal_zero (ha : ∀ i, (A i).constantCoeff = 0) (i : T) :
    constantCoeff (normal b v A i) = 0 := by simp [normal,ha]

theorem single_if_small {d : I →₀ ℕ} (hd : d.degree ≤ 1) (hn : d ≠ 0) :
    ∃ k, d = Finsupp.single k 1 := by
  obtain ⟨k,hk⟩ := d.support_nonempty_iff.mpr hn
  have hk' : Finsupp.single k 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (d.mem_support_iff.mp hk))
  refine ⟨k,Eq.symm (hk'.eq_or_lt.resolve_right ?_)⟩
  intro h
  have ht := Finsupp.degree_strictMono h
  rw [Finsupp.degree_single] at ht
  exact (not_lt.mpr hd) ht

omit [Fintype T] in
theorem normal_linear (hv : ∀ i, v i ≠ 0) (ha : ∀ i, (A i).constantCoeff = 0)
    (hlin : ∀ i k, ‖b k * coeff (Finsupp.single k 1) (A i)‖ ≤ ‖v i‖)
    (i : T) (m : I →₀ ℕ) (hm : m.degree ≤ 1) : ‖coeff m (normal b v A i)‖ ≤ 1 := by
  by_cases h₀ : m = 0
  · rw [h₀,coeff_zero_eq_constantCoeff_apply,normal_zero ha,norm_zero]; exact zero_le_one
  obtain ⟨k,rfl⟩ := single_if_small hm h₀
  rw [normal,coeff_C_mul,coeff_rescale,Finsupp.prod_single_index
    (h := fun k n => b k ^ n) (pow_zero _),pow_one,norm_mul,norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (hv i)),mul_one]
  exact hlin i k

theorem normal_subst (hv : ∀ i, v i ≠ 0) (ha : ∀ i, (A i).constantCoeff = 0)
    (F : MvPowerSeries T ℂ_[p]) :
    (rescale v F).subst (normal b v A) = rescale b (F.subst A) := by
  have hs := hasSubst_of_constantCoeff_zero (normal_zero (b := b) (v := v) ha)
  rw [rescale_subst ha,rescale_eq_subst,subst_comp_subst_apply (HasSubst.smul_X _) hs]
  congr 1
  funext i
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul hs,subst_C,subst_X hs]
  rw [normal,← mul_assoc,← map_mul,mul_inv_cancel₀ (hv i),map_one,one_mul]

theorem normal_commutes (hv : ∀ i, v i ≠ 0) (ha : ∀ i, (A i).constantCoeff = 0)
    (hG : ∀ i, C (v i)⁻¹ * rescale v (G i) = C c * W i)
    (he : ∀ i, (G i).subst A = rescale (fun _ => c) (A i)) (i : T) :
    C c * (W i).subst (normal b v A) = rescale (fun _ => c) (normal b v A i) := by
  have hs := hasSubst_of_constantCoeff_zero (normal_zero (b := b) (v := v) ha)
  have hh := congrArg (subst (normal b v A)) (hG i).symm
  rw [subst_mul hs,subst_C,subst_mul hs,subst_C,normal_subst hv ha,he] at hh
  rw [hh,normal,map_mul,rescale_rescale,rescale_rescale,mul_comm (fun _ => c)]
  simp only [rescale_eq_subst,subst_C]

theorem integral_commuting_chart
    (hc : c ≠ 0) (hc' : ‖c‖ < 1) (hv : ∀ i, v i ≠ 0) (hv' : ∀ i, ‖v i‖ ≤ 1)
    (ha : ∀ i, (A i).constantCoeff = 0)
    (hlin : ∀ i k, ‖b k * coeff (Finsupp.single k 1) (A i)‖ ≤ ‖v i‖)
    (hw : ∀ i, Integral (W i))
    (hl : ∀ i (m : T →₀ ℕ), m.degree ≤ 1 → coeff m (W i - X i) = 0)
    (hG : ∀ i, C (v i)⁻¹ * rescale v (G i) = C c * W i)
    (he : ∀ i, (G i).subst A = rescale (fun _ => c) (A i)) :
    ∀ i, Integral (rescale b (A i)) := by
  intro i
  have hi := integral_of_commuting hc hc' (normal_zero ha) (normal_linear hv ha hlin)
    hw hl (normal_commutes hv ha hG he) i
  have hk := (Integral.constant (hv' i)).mul hi
  rwa [normal,← mul_assoc,← map_mul,mul_inv_cancel₀ (hv _),map_one,one_mul] at hk

end Colmez.Local.Good
