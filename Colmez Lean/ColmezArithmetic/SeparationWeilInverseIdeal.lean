/-
The local valuation argument adapts Axiom Math c578e9b1,
New/Derivatives/Field/HalfIdeal.lean, lines 174–220, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeil
import New.Derivatives.Field.HalfIdealTransport

/-!
# The actual half-ideal of the marked tower

At every finite place the chosen idele has valuation equal to the
multiplicity of the ideal J. Thus the rational dictionary lattice is
precisely the set of elements sending J into the integer ring.
-/
noncomputable section
open New Ideal NumberField RingOfIntegers IsDedekindDomain.HeightOneSpectrum
open scoped Classical
namespace Colmez.MarkedWeil
variable {E : Type} [Field E] [CMType E] {r : 𝓞 E} {n : ℕ} (W : MarkedWeil r n)

theorem lattice_valuation (γ : Unit → E) :
    letI := W.data
    γ ∈ idealLattice E Unit ↔
      ∀ w : FinPlace E, w.valuation E (γ ()) ≤ WithZero.exp (multiplicity w.asIdeal W.J : ℤ) := by
  let := W.data
  rw [mem_idealLattice_iff_forall_valuation_le_alpha]
  simp only [valuation_algebraMap_finAdele_apply,W.generator]
  exact ⟨fun h => h (),fun h i => by cases i; exact h⟩

theorem lattice_integral (γ : Unit → E) :
    letI := W.data
    γ ∈ idealLattice E Unit ↔ ∀ c ∈ W.J, IsIntegral ℤ ((c : E) * γ ()) := by
  let := W.data
  rw [W.lattice_valuation]
  constructor
  · intro h c hc
    have hv (w : FinPlace E) : w.valuation E ((c : E) * γ ()) ≤ 1 := by
      have h_c : w.valuation E (algebraMap (𝓞 E) E c) ≤
          WithZero.exp (-(multiplicity w.asIdeal W.J : ℤ)) := by
        rw [valuation_of_algebraMap,intValuation_le_pow_iff_mem]
        exact Ideal.le_of_dvd (pow_multiplicity_dvd _ _) hc
      have hmul := mul_le_mul' h_c (h w)
      rw [← WithZero.exp_add,neg_add_cancel,WithZero.exp_zero] at hmul
      rw [map_mul]
      exact hmul
    obtain ⟨z,hz⟩ := mem_integers_of_valuation_le_one E _ hv
    exact hz ▸ z.isIntegral_coe
  · intro h w
    let m := multiplicity w.asIdeal W.J
    have hf : FiniteMultiplicity w.asIdeal W.J := FiniteMultiplicity.of_prime_left w.prime W.nonzero
    have hnd : ¬ w.asIdeal ^ (m + 1) ∣ W.J :=
      hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [Ideal.dvd_iff_le] at hnd
    obtain ⟨c,hc,hn⟩ := IsConcreteLE.not_le_iff_exists.1 hnd
    have hc₀ : c ≠ 0 := fun h₀ => hn (h₀ ▸ Ideal.zero_mem _)
    have hm : multiplicity w.asIdeal (span {c}) ≤ m := by
      have h₁ := (intValuation_le_pow_iff_mem w c (m+1)).not.2 hn
      rw [intValuation_eq_exp_neg_multiplicity _ hc₀,WithZero.exp_le_exp] at h₁
      push_cast at h₁
      omega
    let z : 𝓞 E := ⟨(c : E) * γ (),h c hc⟩
    have hz : w.valuation E (algebraMap (𝓞 E) E z) ≤ 1 := w.valuation_le_one z
    have he : algebraMap (𝓞 E) E z = algebraMap (𝓞 E) E c * γ () := rfl
    rw [he,map_mul,valuation_of_algebraMap,intValuation_eq_exp_neg_multiplicity _ hc₀,
      WithZero.exp_neg,inv_mul_le_iff₀ WithZero.exp_pos,mul_one] at hz
    exact hz.trans (WithZero.exp_le_exp.mpr (by exact_mod_cast hm))

end Colmez.MarkedWeil
