import ColmezArithmetic.RankMomentMass

/-!
# Open-cell normalization of the Siegel constant

The logarithmic calculation is adapted from Axiom Math,
`New/Spanning/Unfolding/FillingAdmissible.lean`, lines 1104–1159,
revision c578e9b1, under Apache 2.0. See `third_party/erh-totally-real`.
We isolate the mass contribution before any estimate of the
relative index or the second moments.
-/

noncomputable section
open New New.Filling New.Shape Real Finset NumberField
open scoped Classical
namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem rank_interval (s : Shape) : s.r = s.k + (2*s.ϱ + 1) := by
  simp [Shape.r, Shape.k]
  omega

theorem rank_count (s : Shape) : ((Ico s.k s.r).card : ℝ) = 2*s.ϱ+1 := by
  rw [Nat.card_Ico, rank_interval, Nat.add_sub_cancel_left]
  push_cast
  rfl


theorem rank_sum (s : Shape) :
    ∑ i ∈ Ico s.k s.r, (i : ℝ) = (2*s.ϱ+1) * (s.k + s.ϱ) := by
  have h := sum_range_id_mul_two (2*s.ϱ+1)
  rw [← Nat.cast_sum _ fun i : ℕ ↦ i, sum_Ico_eq_sum_range, rank_interval,
    add_tsub_cancel_left, sum_add_distrib, sum_const, Finset.card_range, smul_eq_mul]
  norm_cast
  norm_num at h
  linarith

theorem cell_log (s : Shape) :
    log s.openCellConst =
      log 2 + s.k * log π - log (s.k - 1).factorial + ∑ i ∈ Ico s.k s.r, log i.factorial -
        (2 * s.ϱ + 1) * (log 2 + (s.k + s.ϱ + 1) * log π) := by
  have hkr : s.k ≤ s.r := by rw [rank_interval]; omega
  have hv : volU s.r = volU s.k * ∏ i ∈ Ico s.k s.r, 2 * π ^ (i + 1) / i.factorial := by
    simp only [volU, sphereDensity, add_tsub_cancel_right, one_pow, mul_one,
      prod_range_mul_prod_Ico _ hkr]
  have hp (i : ℕ) (_ : i ∈ Ico s.k s.r) : 2 * π ^ (i+1) / (i.factorial : ℝ) ≠ 0 := by positivity
  rw [openCellConst, hv, sphereDensity, one_pow, mul_one, div_mul_eq_div_div,
    div_self (volU_pos s.k).ne', one_div, log_mul (inv_ne_zero (prod_ne_zero_iff.mpr hp))
      (by positivity), log_inv, log_prod hp]
  simp (disch := positivity) only [log_div, log_mul, log_pow]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
    Nat.cast_add, Nat.cast_one, rank_count, rank_sum]
  ring

def adjusted : ℝ :=
  S.siegelConst * (((S.N : ℝ)^𝔰.k)^numInfPlaces E)^2 *
    volÔ E ^ (𝔰.ϱ + 1 + 2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k))) /
    (𝔰.openCellConst ^ numInfPlaces E * (√√|(NumberField.discr E : ℝ)| ^ 𝔰.ϱ)^2)

theorem root_eq (E : Type) [Field E] [CMType E] :
    √√|(NumberField.discr E : ℝ)| = √(rootDiscr E ^ numInfPlaces E) := by
  have := New.rootDiscr_pos E
  rw [abs_discr_eq_rootDiscr_pow, sqrt_sq (by positivity)]

theorem adjusted_pos : 0 < adjusted S := by
  have := S.N_prime.pos
  have := New.rootDiscr_pos E
  have := 𝔰.openCellConst_pos
  rw [adjusted, siegelConst, root_eq, volÔ_eq]
  positivity

set_option maxHeartbeats 600000 in
theorem adjusted_log :
    log (adjusted S) = (numInfPlaces E : ℝ) * 𝔰.k * log S.N -
      ∑ i ∈ Ico 𝔰.k 𝔰.r, (numInfPlaces E : ℝ) *
        ((i + 1/2) * log (rootDiscr E) + log i.factorial - (i+1) * log (2*π)) := by
  have := S.N_prime.pos
  have := New.rootDiscr_pos E
  have := 𝔰.openCellConst_pos
  rw [adjusted, siegelConst, volÔ_eq, root_eq, ← mul_sum]
  simp (disch := positivity) only [log_div, log_mul, log_pow, log_inv, log_sqrt, cell_log]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul,
    rank_sum, rank_count]
  push_cast
  ring

end Colmez.RankFilling
