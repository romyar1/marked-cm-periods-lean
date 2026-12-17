import ColmezArithmetic.LocalAlternation
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The factorial contribution of the alternating operators

Legendre's formula is used in each direction variable. The bound is
uniform in the monomial and uses the number of variables, not the
number of boxes, as the coefficient of the digit error.
-/

noncomputable section
namespace Colmez.Local

open New Finset Fintype MvPolynomial Matrix

variable {I m R : Type} [Fintype I] [Fintype m] [DecidableEq m]
    [CommRing R] {κ : I → ℕ → ℕ} {p : ℕ} [hp : Fact p.Prime]

theorem operators_map {S : Type} [CommRing S] (φ : R →+* S) (t : WeylIndex m κ) :
    (operators R t).map φ = operators S t := by
  simp [operators, RingHom.map_det, Matrix.map]

theorem operators_homogeneous (R : Type) [CommRing R] (t : WeylIndex m κ) :
    (operators R t).IsHomogeneous (boxes κ (card m)) := by
  have hcard : boxes κ (card m) =
      ∑ i : I, ∑ h : Fin (card m), ∑ _ : Fin (κ i h), (h : ℕ) := by
    simp [boxes, sum_range, mul_comm]
  rw [operators, hcard]
  refine IsHomogeneous.prod _ _ _ fun i _ => .prod _ _ _ fun h _ =>
    .prod _ _ _ fun j _ => ?_
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  have hu : (∏ b : Fin h, (X (i, (t i).1 h j (s b), (⟨h, b⟩ : Position m)) :
      MvPolynomial (Variables I m) R)).IsHomogeneous h := by
    simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun b _ =>
      isHomogeneous_X R ((i, (t i).1 h j (s b), (⟨h, b⟩ : Position m)) : Variables I m)
  simpa only [map_intCast, of_apply] using hu.C_mul ((Equiv.Perm.sign s : ℤ) : R)

variable {σ : Type} [Fintype σ] {H ℓ B : ℕ}

theorem factorial_bound (d : σ →₀ ℕ) (hl : d.degree ≤ H) (hb : Fintype.card σ ≤ B) :
    ‖d.prod fun (_ : σ) (k : ℕ) => (k.factorial : ℂ_[p])‖ ≤
      (p : ℝ) ^ (B * (1 + Real.logb p H) - d.degree / (p - 1 : ℝ)) := by
  have h₁ : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h₀ : (0 : ℝ) < p := zero_lt_one.trans h₁
  have hlog := Real.natLog_le_logb H p
  have haux (s : σ) :
      -(((d s : ℝ) - (p.digits (d s)).sum) / (p - 1)) ≤
        1 + Real.logb p H - (d s : ℝ) / (p - 1) := by
    have hd := digits_sum_div_le_of_lt_pow (p := p) (((d.le_degree s).trans hl).trans_lt
      (Nat.lt_pow_succ_log_self hp.out.one_lt H))
    rw [sub_div]
    rw [Nat.cast_succ] at hd
    linarith
  rw [Finsupp.prod_fintype _ _ (by simp), norm_prod]
  simp_rw [norm_factorial_eq_rpow]
  rw [← Real.rpow_sum_of_pos h₀]
  apply Real.rpow_le_rpow_of_exponent_le h₁.le
  apply (Finset.sum_le_sum (s := univ) (fun s _ => haux s)).trans
  rw [Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Finset.sum_div,
    ← Nat.cast_sum, ← Finsupp.degree_eq_sum]
  have hnonneg : 0 ≤ Real.logb p H := (Nat.cast_nonneg _).trans hlog
  gcongr

/-- A homogeneous differential operator and a single integral layer of
the series suffice. No analytic convergence is needed. -/
theorem integral_jet_le {Q : MvPolynomial σ (valRingCp p)} (hQ : Q.IsHomogeneous ℓ)
    (hℓ : ℓ ≤ H) (hb : Fintype.card σ ≤ B) {F : MvPowerSeries σ ℂ_[p]}
    (hF : ∀ d : σ →₀ ℕ, d.degree = ℓ → ‖F.coeff d‖ ≤ 1) :
    ‖jet ℂ_[p] (Q.map (valRingCp p).subtype) F‖ ≤
      (p : ℝ) ^ (B * (1 + Real.logb p H) - ℓ / (p - 1 : ℝ)) := by
  conv_lhs => rw [Q.as_sum, map_sum, map_sum, LinearMap.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd => ?_
  have he : d.degree = ℓ := by
    by_contra hn
    exact mem_support_iff.mp hd (hQ.coeff_eq_zero hn)
  rw [map_monomial, jet_monomial, norm_mul, norm_mul]
  have hi : ‖(valRingCp p).subtype (Q.coeff d)‖ ≤ 1 := (Q.coeff d).property
  have hf := factorial_bound (p := p) d (he.trans_le hℓ) hb
  rw [he] at hf
  exact (mul_le_of_le_one_right (by positivity) (hF d he)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hi).trans hf)

/-- The loss in §8 with exactly the rank and place counts from the
substitution, evaluated on a series integral to the required order. -/
theorem operators_le (t : WeylIndex m κ) {F : MvPowerSeries (Variables I m) ℂ_[p]}
    (hℓ : boxes κ (card m) ≤ H)
    (hF : ∀ d : Variables I m →₀ ℕ, d.degree ≤ H → ‖F.coeff d‖ ≤ 1) :
    ‖jet ℂ_[p] (operators ℂ_[p] t) F‖ ≤
      (p : ℝ) ^ (↑(card I * card m ^ 3 : ℕ) * (1 + Real.logb p H) -
        boxes κ (card m) / (p - 1 : ℝ)) := by
  rw [← operators_map (valRingCp p).subtype]
  exact integral_jet_le (operators_homogeneous _ t) hℓ (variable_count I m)
    fun d hd => hF d (hd.trans_le hℓ)

end Colmez.Local
