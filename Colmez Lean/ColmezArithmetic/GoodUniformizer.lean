import ColmezArithmetic.GoodResiduePeriod
import Lib.ClassField.Places.ValuationSubrings

/-!
# Normalization of the uniformizer in the actual p-adic embedding
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField
open scoped Classical
local instance uniformizerPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {E : Type} [Field E] [NumberField E] (p : Nat.Primes)
    (φ : E →+* PadicAlgCl p.val)

/-- In the norm attached to the finite embedding, a uniformizer
of the local field has valuation 1/e. Compare Axiom Math,
`Lib/GroupScheme/Raynaud/TameRootValuation.lean`. -/
theorem uniformizer_norm (z : 𝓞 E) (hz : z ∈ (placeOfEmb φ).asIdeal)
    (hz' : z ∉ (placeOfEmb φ).asIdeal ^ 2) :
    ‖φ z‖ = (p.val : ℝ) ^ (-(1 / ((placeOfEmb φ).asIdeal.ramificationIdx ℤ : ℝ))) := by
  let w := placeOfEmb φ
  let e := w.asIdeal.ramificationIdx ℤ
  have he : 0 < e := w.asIdeal.ramificationIdx_pos ℤ
  have hp : (p.val : 𝓞 E) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hz₀ : z ≠ 0 := fun h => hz' (h ▸ Ideal.zero_mem _)
  have ht : multiplicity w.asIdeal (Ideal.span {z}) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one,Ideal.dvd_span_singleton]; exact hz
    · rw [Ideal.dvd_span_singleton]; exact hz'
  have hq : multiplicity w.asIdeal (Ideal.span {(p.val : 𝓞 E)}) = e := by
    let := padic_place_liesOver φ
    have hm : Ideal.map (algebraMap ℤ (𝓞 E)) (Ideal.span {(p.val : ℤ)}) =
        Ideal.span {(p.val : 𝓞 E)} := by rw [Ideal.map_span,Set.image_singleton,map_natCast]
    rw [← hm]
    exact (Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      (Ideal.span {(p.val : ℤ)}) w.asIdeal (by rw [hm]; exact mt Ideal.span_singleton_eq_bot.mp hp)).symm
  have hvalp : w.valuation E (p.val : E) = w.intValuation (p.val : 𝓞 E) := by
    simpa using w.valuation_of_algebraMap (K := E) (p.val : 𝓞 E)
  have hv : w.valuation E ((z : E) ^ e) = w.valuation E (p.val : E) := by
    rw [map_pow,w.valuation_of_algebraMap z,w.intValuation_eq_exp_neg_multiplicity hz₀,
      ht,Nat.cast_one,hvalp]
    simp [w.intValuation_eq_exp_neg_multiplicity hp,hq]
  have hnorm : ‖φ z‖ ^ e = (p.val : ℝ)⁻¹ := by
    simpa [Valuation.comap_apply,← NNReal.coe_inj,norm_p_eq_inv] using
      (isEquiv_placeOfEmb φ).eq_iff.mpr hv
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) he.ne').mp
  change ‖φ z‖ ^ e = ((p.val : ℝ) ^ (-(1 / (e : ℝ)))) ^ e
  rw [hnorm,← Real.rpow_mul_natCast hp₀.le,neg_mul,
    div_mul_cancel₀ _ (by exact_mod_cast he.ne'),Real.rpow_neg_one]

end Colmez.Local.Good
