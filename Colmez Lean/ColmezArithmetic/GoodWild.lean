import ColmezArithmetic.GoodNormal
import Lib.GroupScheme.Tate.ScaledEndomorphisms

/-!
# The wild exponential from commuting unscaled endomorphisms
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed
open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi Tate.ScaledEndomorphisms

variable {p h ram : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {I : Type}
    {π₀ : ℂ_[p]} {P G : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]}

/-- The unscaled linear and character data of one local CM factor.
Here P and G are the endomorphisms [π] and [p], respectively.
These are the hypotheses of the Axiom Math scaled-endomorphism theorem. -/
structure WildLaws (h ram : ℕ) (d : ℕ → ℕ) (π₀ : ℂ_[p])
    (P G : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]) : Prop where
  height : 0 < h
  ramification : 0 < ram
  norm_pi : ‖π₀‖ = (p : ℝ) ^ (-(1 / (ram : ℝ)))
  integral_pi : ∀ x, Integral (P x)
  zero_pi : ∀ x, constantCoeff (P x) = 0
  char_pi : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
    (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ)
  shift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
    if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0
  last : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
    ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π₀‖ ^ (d x.1 - (y.2 : ℕ))
  last_zero : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
    ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π₀‖ ^ (d x.1 - (y.2 : ℕ))
  integral_p : ∀ x, Integral (G x)
  zero_p : ∀ x, constantCoeff (G x) = 0
  char_p : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
    (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ)
  linear_p : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : ℂ_[p]) else 0
  commute : ∀ x, (G x).subst P = (P x).subst G

namespace WildLaws

variable (H : WildLaws h ram d π₀ P G)

include H in
theorem p_le_pi : ‖(p : ℂ_[p])‖ ≤ ‖π₀‖ := by
  have hram : (1 : ℝ) ≤ ram := by exact_mod_cast H.ramification
  rw [H.norm_pi,norm_p_eq_inv,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
    (neg_le_neg (one_div_le_one_div_of_le zero_lt_one hram |>.trans (by simp)))

include H in
theorem bounded {t : ℕ → ℂ_[p]}
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (x : Coord h d) : ‖lam t π₀ x‖ ≤ 1 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [lam,norm_mul,norm_pow,ht _ x.1.isLt (Fin.pos x.2)]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (norm_pi_le_one hp H.norm_pi))).trans ?_
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Fact.out : p.Prime).one_le)
  exact neg_nonpos.mpr (Rat.cast_nonneg.mpr
    (CarryWeight.radius_nonneg hp _ _ (fun k => by unfold rowCost; positivity) _))

include H in
theorem scaled_integral {t : ℕ → ℂ_[p]}
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (x : Coord h d) : Integral (W t π₀ (p : ℂ_[p]) G x) := by
  have hp := (Fact.out : p.Prime)
  have hp₀ : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact norm_coeff_W_le_one hp.two_le H.height H.ramification H.norm_pi ht hp₀ H.p_le_pi
    H.integral_pi H.zero_pi H.char_pi H.shift H.last H.last_zero
    H.integral_p H.zero_p H.char_p H.linear_p H.commute x

include H in
theorem scaled_linear {t : ℕ → ℂ_[p]}
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (x : Coord h d) (m : Coord h d →₀ ℕ) (hm : m.degree ≤ 1) :
    coeff m (W t π₀ (p : ℂ_[p]) G x - X x) = 0 := by
  have hp := (Fact.out : p.Prime)
  have hp₀ : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [map_sub]
  by_cases hz : m = 0
  · rw [hz,coeff_zero_eq_constantCoeff_apply,constantCoeff_W _ _ _ H.zero_p,
      coeff_zero_eq_constantCoeff_apply,constantCoeff_X,sub_zero]
  obtain ⟨y,rfl⟩ := single_if_small hm hz
  rw [coeff_single_W hp.two_le H.norm_pi ht hp₀ H.linear_p,coeff_X]
  simp [Finsupp.single_eq_single_iff]

include H in
/-- Transport the integral tangent bound through the [p] equation.
There is no hypothesis on the higher coefficients of A. -/
theorem integral {t : ℕ → ℂ_[p]} {b : I → ℂ_[p]}
    {A : Coord h d → MvPowerSeries I ℂ_[p]}
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (ha : ∀ x, (A x).constantCoeff = 0)
    (hlin : ∀ x k, ‖b k * coeff (Finsupp.single k 1) (A x)‖ ≤ ‖lam t π₀ x‖)
    (he : ∀ x, (G x).subst A = rescale (fun _ => (p : ℂ_[p])) (A x)) :
    ∀ x, Integral (rescale b (A x)) := by
  have hp := (Fact.out : p.Prime)
  have hp₀ : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp₁ : ‖(p : ℂ_[p])‖ < 1 := by
    rw [norm_p_eq_inv]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  exact integral_commuting_chart hp₀ hp₁ (lam_ne_zero hp.two_le H.norm_pi ht)
    (H.bounded ht) ha hlin (H.scaled_integral ht) (H.scaled_linear ht)
    (scaled_eq_C_mul_W t π₀ hp₀ G) he

end WildLaws

end Colmez.Local.Good
