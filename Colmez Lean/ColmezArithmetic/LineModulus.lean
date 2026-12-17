import ColmezArithmetic.LineRamification
import ColmezArithmetic.ConductorInduction
import SharedLean.CM.LogNorm

/-!
# Passing from local conductor exponents to an ideal norm

An ideal with the specified ramification multiplicities has logarithmic
absolute norm equal to the relative conductor. Extension of the ideal
to the top field absorbs the inertia multiplicities exactly.
-/
noncomputable section
open NumberField Finset Module SharedLean.CM
open scoped Classical
namespace Colmez
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [IsGalois F K]
local notation "A" => (K ≃ₐ[F] K)

def HasConductor (χ : A →* ℂ) (m : Ideal (𝓞 F)) : Prop :=
  m ≠ ⊥ ∧ ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ →
    ∀ W : Ideal (𝓞 K), W.IsPrime → W.LiesOver w →
      conductorNumerator χ W = multiplicity w m * Fintype.card (W.inertia A)

variable {χ : (K ≃ₐ[F] K) →* ℂ} {m w : Ideal (𝓞 F)} {W : Ideal (𝓞 K)}

theorem HasConductor.support (h : HasConductor χ m) (w : Ideal (𝓞 F))
    [w.IsPrime] (hw : w ≠ ⊥) (W : Ideal (𝓞 K)) [W.IsPrime] [W.LiesOver w] :
    w ∣ m ↔ ¬ W.inertia A ≤ χ.ker := by
  let : FaithfulSMul A (𝓞 K) := IsGaloisGroup.faithful (𝓞 F)
  have hv := Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hw W) inferInstance
  have hm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hw inferInstance) h.1
  rw [← conductorNumerator_eq_zero χ hv, h.2 w inferInstance hw W inferInstance inferInstance,
    mul_eq_zero, or_iff_left Fintype.card_ne_zero, multiplicity_eq_zero hm, not_not]

theorem HasConductor.extended (h : HasConductor χ m) (hp : Prime W) :
    conductorNumerator χ W = multiplicity W (m.map (algebraMap (𝓞 F) (𝓞 K))) := by
  have := Ideal.isPrime_of_prime hp
  let w := W.under (𝓞 F)
  have hw : w ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hp.ne_zero
  have hv := Ideal.prime_of_isPrime hw inferInstance
  have := Ring.HasFiniteQuotients.finiteQuotient hw
  have := (inferInstance : w.IsPrime).isMaximal hw
  rw [h.2 w inferInstance hw W inferInstance inferInstance, mul_comm, ← Nat.card_eq_fintype_card,
    Ideal.card_inertia_eq_ramificationIdxIn w, Ideal.ramificationIdxIn_eq_ramificationIdx _ W A,
    ← Ideal.ramificationIdx'_eq_ramificationIdx w W hw]
  symm
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul h.1 hv.irreducible
    hp.irreducible hp.ne_zero, Nat.cast_mul,
    (FiniteMultiplicity.of_prime_left hv h.1).emultiplicity_eq_multiplicity]

theorem HasConductor.log_norm (h : HasConductor χ m) :
    relativeConductor χ = (Real.log (m.absNorm : ℝ) : ℂ) := by
  let : FaithfulSMul A (𝓞 K) := IsGaloisGroup.faithful (𝓞 F)
  let I (g : A) := conjugateDifference g (𝓞 K)
  have hi (g : A) (hg : g ∈ univ.erase (1 : A)) : I g ≠ ⊥ :=
    conjugateDifference_ne_bot (mem_erase.mp hg).1 _
  have hj : m.map (algebraMap (𝓞 F) (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h.1
  have he := log_norm_linear _ I (fun g => 1 - χ g) hi hj (fun P hp => by
    rw [← h.extended hp, ← difference_numerator χ hp, ← add_sum_erase _ _ (mem_univ (1 : A))]
    simp only [map_one, sub_self, zero_mul, zero_add, I])
  have hn : (finrank F K : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := F) (M := K)).ne'
  have hf : (finrank ℚ F : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  rw [relativeConductor, ← add_sum_erase _ _ (mem_univ (1 : A)), map_one, sub_self,
    zero_mul, zero_add]
  simp only [differenceWeight, Complex.ofReal_div, Complex.ofReal_natCast, ← mul_div_assoc,
    ← sum_div]
  rw [show (∑ g ∈ univ.erase (1 : A), (1 - χ g) *
      (Real.log ((conjugateDifference g (𝓞 K)).absNorm : ℝ) : ℂ)) = _ from he,
    Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, Nat.cast_pow,
    Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast, ← finrank_mul_finrank ℚ F K,
    Nat.cast_mul]
  field_simp

end Colmez
