import ColmezArithmetic.GoodLocalMap
import ColmezArithmetic.GoodUniformizer

/-!
# Congruences at an algebraic prime imply convergence in its embedding
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField Filter Topology
open scoped Classical
attribute [local instance] periodPrime

variable {E : Type} [Field E] [NumberField E]
    (p : Nat.Primes) (φ : E →+* PadicAlgCl p.val)

theorem congruence_norm {z : 𝓞 E}
    (hz : z ∈ (placeOfEmb φ).asIdeal) (hz' : z ∉ (placeOfEmb φ).asIdeal ^ 2)
    {y : 𝓞 E} {n : ℕ} (hy : y ∈ (placeOfEmb φ).asIdeal ^ n) :
    ‖(integralAt p φ y : ℂ_[p.val])‖ ≤ ‖φ z‖ ^ n := by
  let w := placeOfEmb φ
  have hn : z ≠ 0 := fun h => hz' (h ▸ Ideal.zero_mem _)
  have ht : multiplicity w.asIdeal (Ideal.span {z}) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one,Ideal.dvd_span_singleton]; exact hz
    · rw [Ideal.dvd_span_singleton]; exact hz'
  have hv : w.valuation E (y : E) ≤ w.valuation E ((z : E) ^ n) := by
    rw [map_pow,w.valuation_of_algebraMap z,w.valuation_of_algebraMap y,
      w.intValuation_eq_exp_neg_multiplicity hn,ht,← WithZero.exp_nsmul]
    simpa using (w.intValuation_le_pow_iff_mem y n).mpr hy
  change ‖(φ y : ℂ_[p.val])‖ ≤ _
  rw [PadicComplex.norm_extends]
  simpa [Valuation.comap_apply,← NNReal.coe_le_coe] using
    (isEquiv_placeOfEmb φ _ _).mpr hv

theorem congruence_limit {z : 𝓞 E}
    (hz : z ∈ (placeOfEmb φ).asIdeal) (hz' : z ∉ (placeOfEmb φ).asIdeal ^ 2)
    {x : 𝓞 E} {y : ℕ → 𝓞 E} (hy : ∀ n, x - y n ∈ (placeOfEmb φ).asIdeal ^ n) :
    Tendsto (fun n => (integralAt p φ (y n) : ℂ_[p.val])) atTop
      (𝓝 (integralAt p φ x : ℂ_[p.val])) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((mem_placeOfEmb φ z).mp hz))
  rw [norm_sub_rev]
  have hh := congruence_norm p φ hz hz' (hy n)
  rw [map_sub] at hh
  exact hh

end Colmez.Local.Good
