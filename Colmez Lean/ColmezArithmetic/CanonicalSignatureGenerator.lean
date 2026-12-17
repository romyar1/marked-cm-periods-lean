import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Basic.Complex.Basic

/-!
# Extending an eigencharacter from one integral generator

An integral primitive element generates an order of full rank. Clearing
denominators allows its eigenvectors in characteristic zero to be used
for the whole ring of integers.
-/
noncomputable section
open NumberField Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace Colmez.Signature
variable {E : Type} [Field E] [NumberField E]

theorem generator (E : Type) [Field E] [NumberField E] :
    ∃ t : 𝓞 E, Function.Injective (fun τ : E →ₐ[ℚ] ℂ => τ (t : E)) ∧
      adjoin ℚ ({(t : E)} : Set E) = ⊤ := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  obtain ⟨n,hn,h⟩ := exists_integral_multiples ℤ ℚ ({b.gen} : Finset E)
  let t : 𝓞 E := ⟨n • b.gen,h _ (Finset.mem_singleton_self _)⟩
  refine ⟨t,fun {τ υ} he => b.algHom_ext ?_,PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := b) ?_⟩
  · change τ (n • b.gen) = υ (n • b.gen) at he
    rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at he
    exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℂ) ≠ 0) he
  · have hh : (n : ℚ) • b.gen ∈ adjoin ℚ ({(t : E)} : Set E) := by
      rw [Int.cast_smul_eq_zsmul]
      exact subset_adjoin (Set.mem_singleton (t : E))
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    simpa only [inv_smul_smul₀ hn'] using (adjoin ℚ ({(t : E)} : Set E)).smul_mem hh (n : ℚ)⁻¹

theorem clear {t : 𝓞 E} (ht : adjoin ℚ ({(t : E)} : Set E) = ⊤) (a : 𝓞 E) :
    ∃ n : ℤ, n ≠ 0 ∧ n • a ∈ adjoin ℤ ({t} : Set (𝓞 E)) := by
  have ha : (a : E) ∈ adjoin ℚ ({(t : E)} : Set E) := by rw [ht]; trivial
  obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval _ _ ha
  obtain ⟨n,hn,hq⟩ := IsLocalization.integerNormalization_spec ℤ⁰ p
  let q := IsLocalization.integerNormalization ℤ⁰ p
  have he : aeval (t : E) q = n • (a : E) := by
    rw [← hp]
    simpa only [q,aeval_map_algebraMap,AlgHom.map_smul_of_tower] using congr(aeval (t : E) $hq)
  refine ⟨n,nonZeroDivisors.ne_zero hn,?_⟩
  have hc : aeval t q = n • a := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_zsmul,← aeval_algebraMap_apply]
    exact he
  rw [← hc]
  exact aeval_mem_adjoin_singleton _ _

end Colmez.Signature
