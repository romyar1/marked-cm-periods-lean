/-
Adapted from Axiom Math, erh-totally-real, revision
c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
Source in lean/New/Derivatives/Vacuum/
VacuumDescent.lean, lines 90–110, 173–249 and 290–320.
The imports and namespace have been restricted to isolate principalization
from the analytic estimates in the original module.
-/
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

noncomputable section
namespace Colmez.Principalize
open NumberField RingOfIntegers Ideal IsDedekindDomain
/-- In any Dedekind domain `R`, if `I ^ h = J ^ h` for nonzero ideals `I, J` and `h > 0`, then
`I = J` (valuation-by-valuation uniqueness / torsion-freeness of ideals; `physical-vacuum-descent.md`
§2 eq. (2)). -/
theorem ideal_eq_of_pow_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) {h : ℕ} (hh : 0 < h) (heq : I ^ h = J ^ h) :
    I = J := by
  have h_eq_nf : UniqueFactorizationMonoid.normalizedFactors (I ^ h) =
      UniqueFactorizationMonoid.normalizedFactors (J ^ h) := congrArg _ heq
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow] at h_eq_nf
  have h_nf : UniqueFactorizationMonoid.normalizedFactors I =
      UniqueFactorizationMonoid.normalizedFactors J := by
    ext p
    have hcnt := congrArg (Multiset.count p) h_eq_nf
    simp only [Multiset.count_nsmul] at hcnt
    exact Nat.eq_of_mul_eq_mul_left hh hcnt
  have h_assoc : Associated I J :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hI hJ).2 h_nf
  obtain ⟨u, hu⟩ := h_assoc
  have hu_top : (u : Ideal R) = ⊤ := Ideal.isUnit_iff.1 u.isUnit
  simpa [hu_top] using hu

section Principalization

variable {W : Type} [Field W] [CharZero W]

/-- Lifting an inclusion of number subfields `K ≤ K'` in a common overfield to the ring-of-integers inclusion
`𝓞 K →+* 𝓞 K'`. -/
def ringOfIntegersIncl {K K' : IntermediateField ℚ W} (h : K ≤ K') : 𝓞 K →+* 𝓞 K' :=
  RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom

/-- Principality is preserved under further extension of number subfields (`K ≤ K' ≤ K''`). -/
lemma ideal_map_ringOfIntegersIncl_comp {K K' K'' : IntermediateField ℚ W}
    (h₁ : K ≤ K') (h₂ : K' ≤ K'') (I : Ideal (𝓞 K)) :
    I.map (ringOfIntegersIncl (h₁.trans h₂)) =
      (I.map (ringOfIntegersIncl h₁)).map (ringOfIntegersIncl h₂) := by
  rw [Ideal.map_map]
  rfl

private lemma ringOfIntegersIncl_injective {K K' : IntermediateField ℚ W} (h : K ≤ K') :
    Function.Injective (ringOfIntegersIncl h) := by
  intro a b hab
  apply RingOfIntegers.ext
  apply Subtype.ext
  exact congrArg (fun z : 𝓞 K' ↦ ((z : K') : W)) hab

private lemma ideal_map_ringOfIntegersIncl_ne_bot {K K' : IntermediateField ℚ W} (h : K ≤ K')
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I.map (ringOfIntegersIncl h) ≠ ⊥ := by
  intro hbot
  apply hI
  rw [eq_bot_iff]
  intro x hx
  have hx' : ringOfIntegersIncl h x ∈ I.map (ringOfIntegersIncl h) := Ideal.mem_map_of_mem _ hx
  rw [hbot, Submodule.mem_bot] at hx'
  exact (Submodule.mem_bot (𝓞 K)).2 (ringOfIntegersIncl_injective h (hx'.trans (map_zero _).symm))

private lemma isIntegral_of_pow_eq_ringOfIntegers {K : IntermediateField ℚ W}
    {x : W} {a : 𝓞 K} {n : ℕ} (hn : 0 < n) (hx : x ^ n = ((a : K) : W)) :
    IsIntegral ℤ x := by
  obtain ⟨p, hp_monic, hp_eval⟩ := a.2.map K.val.toRingHom.toIntAlgHom
  refine ⟨p.comp (Polynomial.X ^ n),
    hp_monic.comp (Polynomial.monic_X_pow n) (by simp [hn.ne']), ?_⟩
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, hx]
  exact hp_eval

private lemma isIntegral_sub_of_mem {K' : IntermediateField ℚ W} {z : W}
    (hz_mem : z ∈ K') (hz_int : IsIntegral ℤ z) :
    IsIntegral ℤ (⟨z, hz_mem⟩ : K') := by
  obtain ⟨q, hq_monic, hq_eval⟩ := hz_int
  refine ⟨q, hq_monic, ?_⟩
  apply K'.val.injective
  have hcomp : (K'.val : K' →+* W).comp (Int.castRingHom K') = Int.castRingHom W :=
    RingHom.ext fun n ↦ by simp
  change (K'.val : K' →+* W) (Polynomial.eval₂ (Int.castRingHom K') ⟨z, hz_mem⟩ q) =
    (K'.val : K' →+* W) 0
  rw [Polynomial.hom_eval₂, hcomp, map_zero]
  exact hq_eval

private lemma exists_root_extension [IsAlgClosed W] (K : IntermediateField ℚ W) [NumberField K]
    (α : 𝓞 K) {n : ℕ} (hn : 0 < n) :
    ∃ (K' : IntermediateField ℚ W) (_ : NumberField K') (hKK' : K ≤ K') (β : 𝓞 K'),
      β ^ n = ringOfIntegersIncl hKK' α := by
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : W, β₀ ^ n = ((α : K) : W) :=
    IsAlgClosed.exists_pow_nat_eq ((α : K) : W) hn
  have hβ₀_int : IsIntegral ℤ β₀ := isIntegral_of_pow_eq_ringOfIntegers hn hβ₀
  let K' : IntermediateField ℚ W := K ⊔ IntermediateField.adjoin ℚ ({β₀} : Set W)
  have hKK' : K ≤ K' := le_sup_left
  have hβ₀_mem : β₀ ∈ K' :=
    (le_sup_right : IntermediateField.adjoin ℚ ({β₀} : Set W) ≤ K')
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton β₀))
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({β₀} : Set W)) :=
    IntermediateField.adjoin.finiteDimensional hβ₀_int.tower_top.isAlgebraic.isIntegral
  have : FiniteDimensional ℚ K' := IntermediateField.finiteDimensional_sup K _
  have : NumberField K' := {}
  let β : 𝓞 K' := ⟨⟨β₀, hβ₀_mem⟩, isIntegral_sub_of_mem hβ₀_mem hβ₀_int⟩
  refine ⟨K', inferInstance, hKK', β, ?_⟩
  apply RingOfIntegers.ext
  apply Subtype.ext
  exact hβ₀

/-- **Stagewise ideal principalisation (`physical-vacuum-descent.md` §2 eq. (2)):**
For any number subfield `K : IntermediateField ℚ W` and any nonzero integral ideal `I` of
`𝓞 K`, adjoining an `h`-th root `β` of a generator `α` of `I ^ h` (`h = classNumber K`) produces
a finite extension `K' : IntermediateField ℚ W` (`K ≤ K'`, `NumberField K'`) in which `I`
becomes principal: `I.map (ringOfIntegersIncl hKK') = Ideal.span {β}` with `β ≠ 0`. -/
theorem exists_intermediateField_principalizing_ideal [IsAlgClosed W]
    (K : IntermediateField ℚ W) [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ (K' : IntermediateField ℚ W) (_ : NumberField K') (hKK' : K ≤ K') (β : 𝓞 K'),
      β ≠ 0 ∧ I.map (ringOfIntegersIncl hKK') = Ideal.span {β} := by
  classical
  let h : ℕ := NumberField.classNumber K
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NumberField.classNumber_ne_zero K)
  have h_princ : (I ^ h).IsPrincipal := by
    let I0 : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
    have h1 : ClassGroup.mk0 (I0 ^ h) = 1 := by
      rw [map_pow]
      exact pow_card_eq_one (x := ClassGroup.mk0 I0)
    simpa [I0] using (ClassGroup.mk0_eq_one_iff _).1 h1
  obtain ⟨α, hα⟩ := h_princ.principal
  have hα_ne : α ≠ 0 := fun h0 ↦ pow_ne_zero h hI (by simpa [h0] using hα)
  obtain ⟨K', hNF', hKK', β, hβ_pow⟩ := exists_root_extension K α hh_pos
  have hβ_ne : β ≠ 0 := fun h0 ↦ hα_ne <| ringOfIntegersIncl_injective hKK' <| by
    rw [← hβ_pow, h0, zero_pow hh_pos.ne', map_zero]
  have hI'_ne : I.map (ringOfIntegersIncl hKK') ≠ ⊥ := ideal_map_ringOfIntegersIncl_ne_bot hKK' hI
  have hβ_span_ne : Ideal.span {β} ≠ (⊥ : Ideal (𝓞 K')) :=
    Ideal.span_singleton_eq_bot.not.2 hβ_ne
  have h_pow : (I.map (ringOfIntegersIncl hKK')) ^ h = (Ideal.span {β}) ^ h := by
    rw [← Ideal.map_pow, hα, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, hβ_pow]
  exact ⟨K', hNF', hKK', β, hβ_ne, ideal_eq_of_pow_eq hI'_ne hβ_span_ne hh_pos h_pow⟩

end Principalization

end Colmez.Principalize
