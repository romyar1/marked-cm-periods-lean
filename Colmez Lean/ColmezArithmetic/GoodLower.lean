import ColmezArithmetic.GoodArguments

/-!
# Integrality from lower coefficients in a nonlinear formal substitution
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Finset

variable {K I σ : Type} [NormedField K] [IsUltrametricDist K] [Fintype I]
    {d : σ →₀ ℕ} {F G : MvPowerSeries σ K} {A : I → MvPowerSeries σ K}

def BelowIndex (d : σ →₀ ℕ) (F : MvPowerSeries σ K) : Prop := ∀ a < d, ‖coeff a F‖ ≤ 1

omit [IsUltrametricDist K] in
theorem below_one : BelowIndex d (1 : MvPowerSeries σ K) := fun a _ => Integral.one a

theorem BelowIndex.mul (hf : BelowIndex d F) (hg : BelowIndex d G) : BelowIndex d (F * G) := by
  classical
  intro a ha
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  rintro ⟨b,c⟩ h
  have he : b + c = a := mem_antidiagonal.mp h
  subst a
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf b (lt_of_le_of_lt le_self_add ha))).trans
    (hg c (lt_of_le_of_lt le_add_self ha))

theorem BelowIndex.pow (hf : BelowIndex d F) (n : ℕ) : BelowIndex d (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact below_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem BelowIndex.prod (h : ∀ i, BelowIndex d (A i)) : BelowIndex d (∏ i, A i) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty => rw [prod_empty]; exact below_one
  | @insert i s hi ih => rw [prod_insert hi]; exact (h i).mul ih

theorem BelowIndex.bound_mul (hf : BelowIndex d F) (hg : BelowIndex d G) (hf₀ : F.constantCoeff = 0)
    (hg₀ : G.constantCoeff = 0) : ‖coeff d (F * G)‖ ≤ 1 := by
  classical
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  rintro ⟨b,c⟩ h
  have he : b + c = d := mem_antidiagonal.mp h
  by_cases hb : b = 0
  · simp [hb,hf₀]
  by_cases hc : c = 0
  · simp [hc,hg₀]
  have h₁ : b < d := he ▸ lt_add_of_pos_right b (pos_iff_ne_zero.mpr hc)
  have h₂ : c < d := he ▸ lt_add_of_pos_left c (pos_iff_ne_zero.mpr hb)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf b h₁)).trans (hg c h₂)

omit [IsUltrametricDist K] in
theorem prod_origin (ha : ∀ i, (A i).constantCoeff = 0) {m : I →₀ ℕ} (hm : m ≠ 0) :
    constantCoeff (∏ i, A i ^ m i) = 0 := by
  obtain ⟨i,hi⟩ := m.support_nonempty_iff.mpr hm
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) (by rw [map_pow,ha,zero_pow (m.mem_support_iff.mp hi)])

theorem nonlinear_term (ha : ∀ i, (A i).constantCoeff = 0) (h : ∀ i, BelowIndex d (A i))
    {m : I →₀ ℕ} (hm : 1 < m.degree) :
    ‖coeff d (m.prod (fun i n => A i ^ n))‖ ≤ 1 := by
  obtain ⟨a,ham,ha₁⟩ := Finsupp.exists_le_degree_eq m 1 hm.le
  have ha₀ : a ≠ 0 := fun he => by simp [he] at ha₁
  have hb₀ : m - a ≠ 0 := by
    intro hz
    have he := le_antisymm (tsub_eq_zero_iff_le.mp hz) ham
    rw [he,ha₁] at hm
    exact lt_irrefl _ hm
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have he : (∏ i, A i ^ m i) = (∏ i, A i ^ a i) * ∏ i, A i ^ (m-a) i := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← pow_add,← Finsupp.add_apply,add_tsub_cancel_of_le ham]
  rw [he]
  exact BelowIndex.bound_mul (BelowIndex.prod (fun i => (h i).pow _))
    (BelowIndex.prod (fun i => (h i).pow _)) (prod_origin ha ha₀) (prod_origin ha hb₀)

end Colmez.Local.Good
