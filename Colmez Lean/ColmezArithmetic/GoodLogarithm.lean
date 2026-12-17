import ColmezArithmetic.GoodRun
import ColmezArithmetic.GoodConjugate

/-!
# Integrality of the scaled logarithm from its marked predecessor terms
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed

variable {p : ℕ} [Fact p.Prime] {I : Type} {R : I → I → ℕ → Prop}
    {ρ : I → ℝ} {t : I → ℂ_[p]} {H A : I → MvPowerSeries I ℂ_[p]}

theorem scale_pos (ht : ∀ i, ‖t i‖ = (p : ℝ) ^ (-ρ i)) (i : I) : 0 < ‖t i‖ := by
  rw [ht]
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem weighted_term (ht : ∀ i, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    (hρ : ∀ i j l, 0 < l → R i j l → 1 + ρ j ≤ (p : ℝ) ^ l * ρ i)
    {i j : I} {d u : ℕ} (h : Run R j i d u) {a : ℂ_[p]} (ha : ‖a‖ ≤ (p : ℝ) ^ u) :
    ‖t j‖ ^ (p ^ d) * ‖a‖ ≤ ‖t i‖ := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  apply (mul_le_mul_of_nonneg_left ha (pow_nonneg (norm_nonneg _) _)).trans
  rw [ht,ht,← Real.rpow_mul_natCast hp0.le,← Real.rpow_natCast (p : ℝ) u,← Real.rpow_add hp0,
    Nat.cast_pow]
  apply Real.rpow_le_rpow_of_exponent_le hp
  linarith [h.gain hp hρ]

theorem LogShape.integral (ht : ∀ i, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    (hρ : ∀ i j l, 0 < l → R i j l → 1 + ρ j ≤ (p : ℝ) ^ l * ρ i)
    (hh : LogShape R H) (i : I) : Integral (conjugated t H i) := by
  intro m
  rw [conjugated,coeff_C_mul,coeff_rescale,norm_mul,norm_inv,
    inv_mul_le_iff₀ (scale_pos ht _),mul_one]
  by_cases he : coeff m (H i) = 0
  · rw [he,mul_zero,norm_zero]; exact norm_nonneg _
  obtain ⟨j,d,u,hr,rfl,ha⟩ := hh i m he
  rw [Finsupp.prod_single_index (h := fun i n => t i ^ n) (pow_zero _),norm_mul,norm_pow]
  exact weighted_term ht hρ hr ha

variable [Fintype I]

theorem integral_exponential (ht : ∀ i, ‖t i‖ = (p : ℝ) ^ (-ρ i)) (hn : ∀ i, 0 ≤ ρ i)
    (hρ : ∀ i j l, 0 < l → R i j l → 1 + ρ j ≤ (p : ℝ) ^ l * ρ i)
    (ha : ∀ i, (A i).constantCoeff = 0) (he : ∀ i, A i + (H i).subst A = X i)
    (hh : LogShape R H) (i : I) : Integral (rescale t (A i)) := by
  have hu (j : I) : ‖t j‖ ≤ 1 := by
    rw [ht]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Fact.out : p.Prime).one_le)
      (neg_nonpos.mpr (hn j))
  exact integral_scaled_parameters (fun j => norm_pos_iff.mp (scale_pos ht j)) hu ha he hh.strict
    (hh.integral ht hρ) i

end Colmez.Local.Good
