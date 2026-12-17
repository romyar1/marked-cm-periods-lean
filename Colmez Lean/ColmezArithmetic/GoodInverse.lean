import ColmezArithmetic.GoodLower

/-!
# Integrality of the inverse of a strict logarithm
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Finset

variable {K I σ : Type} [NormedField K] [IsUltrametricDist K] [Fintype I]
    {A : I → MvPowerSeries σ K} {G : MvPowerSeries I K} {d : σ →₀ ℕ}

theorem below_subst (ha : ∀ i, (A i).constantCoeff = 0) (h : ∀ i, BelowIndex d (A i))
    (hg : Integral G) (hn : ∀ m : I →₀ ℕ, m.degree ≤ 1 → coeff m G = 0) :
    ‖coeff d (G.subst A)‖ ≤ 1 := by
  have hs := hasSubst_of_constantCoeff_zero ha
  rw [coeff_subst hs,finsum_eq_sum _ (coeff_subst_finite hs _ _)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro m _
  rcases le_or_gt m.degree 1 with hm|hm
  · simp [hn m hm]
  rw [smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg m)).trans (nonlinear_term ha h hm)

/-- If the inverse equations are strict and integral, the formal
parameters are integral. The target may be any integral family. -/
theorem strict_integral {L : I → MvPowerSeries I K} {T : I → MvPowerSeries σ K}
    (ha : ∀ i, (A i).constantCoeff = 0) (ht : ∀ i, Integral (T i))
    (hl : ∀ i, Integral (L i)) (hn : ∀ i (m : I →₀ ℕ), m.degree ≤ 1 → coeff m (L i) = 0)
    (he : ∀ i, A i + (L i).subst A = T i) : ∀ i, Integral (A i) := by
  suffices hh : ∀ d, ∀ i, ‖coeff d (A i)‖ ≤ 1 from fun i d => hh d i
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro i
    have hi := congrArg (coeff d) (he i)
    rw [map_add,← eq_sub_iff_add_eq] at hi
    rw [hi,sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le (ht i d) (below_subst ha (fun j a h => ih a h j) (hl i) (hn i))

/-- In particular the inverse of X plus integral terms of degree
at least two is integral. -/
theorem strict_inverse {L A : I → MvPowerSeries I K}
    (ha : ∀ i, (A i).constantCoeff = 0) (hl : ∀ i, Integral (L i))
    (hn : ∀ i (m : I →₀ ℕ), m.degree ≤ 1 → coeff m (L i) = 0)
    (he : ∀ i, (X i + L i).subst A = X i) : ∀ i, Integral (A i) := by
  classical
  apply strict_integral (T := X) ha _ hl hn
  · simpa only [subst_add (hasSubst_of_constantCoeff_zero ha),
      subst_X (hasSubst_of_constantCoeff_zero ha)] using he
  · intro i d
    rw [coeff_X]; split <;> simp

end Colmez.Local.Good
