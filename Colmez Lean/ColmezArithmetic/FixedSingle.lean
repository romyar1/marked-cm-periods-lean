import ColmezArithmetic.FixedAdd

/-!
# The fixed-prime similitude comparison on one block

A coefficient of F^N, up to a polynomial with integral coefficients
in the lower terms, is N times the corresponding coefficient of F.
When N is in the maximal ideal and all rescaling coordinates are
units, the comparison therefore forces integrality.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ K : Type} [DecidableEq σ] [NormedField K] [IsUltrametricDist K]
    {F G : MvPowerSeries σ K} {d : σ →₀ ℕ}

omit [DecidableEq σ] in
theorem lower_pow_le (h : ∀ i < d, ‖coeff i F‖ ≤ 1) (n : ℕ) :
    ∀ i < d, ‖coeff i (F ^ n)‖ ≤ 1 := by
  classical
  induction n with
  | zero => intro i _; rw [pow_zero]; exact Integral.one _
  | succ n ih =>
    intro i hi
    rw [pow_succ, coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    rintro ⟨j,k⟩ hjk
    rw [mem_antidiagonal] at hjk
    subst i
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ih _ (lt_of_le_of_lt le_self_add hi))).trans
      (h _ (lt_of_le_of_lt le_add_self hi))

theorem lower_sub_le (hd : d ≠ 0) (hG : G.constantCoeff = 1)
    (hf : ∀ i < d, ‖coeff i F‖ ≤ 1) (hg : ∀ i < d, ‖coeff i G‖ ≤ 1) :
    ‖lower F G d - coeff d F‖ ≤ 1 := by
  have h : (d, (0 : σ →₀ ℕ)) ∈ antidiagonal d := mem_antidiagonal.mpr (add_zero _)
  rw [lower, ← Finset.insert_erase h, Finset.sum_insert (notMem_erase _ _),
    ite_eq_left (pos_iff_ne_zero.mpr hd), coeff_zero_eq_constantCoeff_apply, hG, mul_one,
    add_sub_cancel_left]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  rintro ⟨i,j⟩ hij
  rw [mem_erase, mem_antidiagonal] at hij
  obtain ⟨hne, rfl⟩ := hij
  split
  · rename_i hj
    have hi : i < i + j := lt_add_of_pos_right _ (pos_iff_ne_zero.mpr (by
      intro he; change j = 0 at he; subst j; simp at hne))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _ hi)).trans (hg _ hj)
  · simp

theorem pow_sub_le (hd : d ≠ 0) (hF : F.constantCoeff = 1)
    (h : ∀ i < d, ‖coeff i F‖ ≤ 1) (n : ℕ) :
    ‖coeff d (F ^ n) - (n : K) * coeff d F‖ ≤ 1 := by
  induction n with
  | zero => simp [coeff_one, hd]
  | succ n ih =>
    rw [pow_succ, triangular _ _ (by simp [hF]), Nat.cast_succ, add_mul, one_mul,
      add_comm (coeff d F), add_sub_add_right_eq_sub, ← sub_add_sub_cancel _ (coeff d (F ^ n))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (lower_sub_le hd hF (lower_pow_le h n) h) ih)

omit [DecidableEq σ] [IsUltrametricDist K] in
theorem unit_rescale_norm {v : σ → K} (hv : ∀ i, ‖v i‖ = 1)
    (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    ‖coeff d (rescale v F)‖ = ‖coeff d F‖ := by
  simp [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow, hv]

/-- Single-block integrality from a rigidified similitude. -/
theorem single_integral (hF : F.constantCoeff = 1) {v : σ → K} (hv : ∀ i, ‖v i‖ = 1)
    {n : ℕ} (hn : ‖(n : K)‖ < 1) (he : Equivalent (rescale v F) (F ^ n)) : Integral F := by
  obtain ⟨U,hU,hu,he⟩ := he
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd : d = 0
    · subst d; simp [hF]
    have hp := hu.lower_le (lower_pow_le ih n)
    have hq := pow_sub_le hd hF ih n
    have he' : coeff d (rescale v F) = (n : K) * coeff d F +
        (coeff d (F ^ n) - (n : K) * coeff d F + lower U (F ^ n) d) := by
      rw [he, triangular _ _ hU, ← add_assoc, add_sub_cancel]
    have hb := IsUltrametricDist.norm_add_le_max ((n : K) * coeff d F)
      (coeff d (F ^ n) - (n : K) * coeff d F + lower U (F ^ n) d)
    rw [← he', unit_rescale_norm hv, norm_mul] at hb
    by_contra! h
    have hlt := mul_lt_of_lt_one_left (zero_lt_one.trans h) hn
    exact h.not_ge (((le_max_iff.mp hb).resolve_left hlt.not_ge).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq hp)))

end Colmez.Local.Fixed
