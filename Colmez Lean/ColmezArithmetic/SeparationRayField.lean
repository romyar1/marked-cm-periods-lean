import ColmezArithmetic.LineCoefficient
import ColmezArithmetic.LineModulus
import ColmezArithmetic.SeparationRay
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# The faithful character of the kernel field

A one-dimensional Artin character descends faithfully to the field cut
out by its kernel. An ideal class map giving Frobenius in that field
therefore has the desired local values, including at the bad primes.
-/
noncomputable section
open NumberField TauCeti.GlobalNumberFields IntermediateField SharedLean.Artin
open scoped Classical
namespace Colmez.Ray
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsGalois F K] (χ : (K ≃ₐ[F] K) →* ℂ)

local notation "L" => (fixedField χ.ker)

def descended : (L ≃ₐ[F] L) →* ℂ :=
  (QuotientGroup.lift χ.ker χ le_rfl).comp
    (IsGalois.normalAutEquivQuotient χ.ker).symm.toMonoidHom

theorem descended_restrict (σ : K ≃ₐ[F] K) :
    descended χ (AlgEquiv.restrictNormalHom L σ) = χ σ := by
  rw [← IsGalois.normalAutEquivQuotient_apply,descended,MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  rfl

theorem descended_eq_one_iff (σ : L ≃ₐ[F] L) : descended χ σ = 1 ↔ σ = 1 := by
  obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective K σ
  rw [descended_restrict, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker,
    IntermediateField.restrictNormalHom_ker,fixingSubgroup_fixedField]

omit [NumberField F] [NumberField K] [IsGalois F K] in
theorem frobenius_restrict (M : IntermediateField F K) [Normal F M]
    {W : Ideal (𝓞 K)} {g : K ≃ₐ[F] K} (h : IsArithFrobAt (𝓞 F) g W) :
    IsArithFrobAt (𝓞 F) (AlgEquiv.restrictNormalHom M g) (W.under (𝓞 M)) := by
  intro x
  rw [Ideal.under_under]
  change algebraMap (𝓞 M) (𝓞 K) (_ - _) ∈ W
  rw [map_sub,map_pow]
  have he : algebraMap (𝓞 M) (𝓞 K) (AlgEquiv.restrictNormalHom M g • x) =
      g • algebraMap (𝓞 M) (𝓞 K) x := by
    exact RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply M g x)
  rw [MulSemiringAction.toAlgHom_apply,he]
  exact h _

theorem off_modulus {m : Modulus F} {w : Ideal (𝓞 F)} [hw : w.IsPrime] (hw0 : w ≠ ⊥)
    (h : ¬ w ∣ m.finitePart) : w ∈ integralIdealsPrimeTo m := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
  refine ⟨hw0,?_⟩
  by_contra hn
  have he := (hw.isMaximal hw0).eq_of_le hn le_sup_left
  exact h (Ideal.dvd_iff_le.mpr (he.symm ▸ le_sup_right))

set_option maxHeartbeats 800000 in
theorem local_values {m : Modulus F} (hm : HasConductor χ m.finitePart)
    (π : RayClassGroup m →* (L ≃ₐ[F] L))
    (hs : ∀ (I : integralIdealsPrimeTo m) (Q : Ideal (𝓞 L)) (_hQ : Q.IsPrime),
      Q.LiesOver (I : Ideal (𝓞 F)) →
        Algebra.IsUnramifiedAt (𝓞 F) Q ∧ IsArithFrobAt (𝓞 F) (π (idealClass m I)) Q) :
    HasLocalValues χ (ideal ((descended χ).comp π)) := by
  intro w hw hw0
  obtain ⟨_,W,hW,ho,g,hg,rfl⟩ := localLine_exists χ (w := w) hw0
  refine ⟨W,hW,ho,g,hg,?_⟩
  have hker : (∀ i : W.inertia (K ≃ₐ[F] K), χ i = 1) ↔
      W.inertia (K ≃ₐ[F] K) ≤ χ.ker :=
    ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.prop⟩
  rw [localValue]
  by_cases hd : w ∣ m.finitePart
  · rw [ite_eq_right (mt hker.mp ((hm.support w hw0 W).mp hd)),ideal_zero_iff]
    exact Or.inr (by rw [sup_eq_left.mpr (Ideal.dvd_iff_le.mp hd)]; exact hw.ne_top)
  have htr := not_not.mp (mt (hm.support w hw0 W).mpr hd)
  let I : integralIdealsPrimeTo m := ⟨w,off_modulus hw0 hd⟩
  let Q := W.under (𝓞 L)
  have hQ : Q.IsPrime := Ideal.IsPrime.under _ W
  have hOver : Q.LiesOver (I : Ideal (𝓞 F)) :=
    ⟨by unfold Q; rw [Ideal.under_under]; exact ho.over⟩
  obtain ⟨hu,hπ⟩ := hs I Q hQ hOver
  have he := isArithFrobAt_eq_of_isUnramifiedAt hπ (frobenius_restrict (fixedField χ.ker) hg)
  rw [ite_eq_left (hker.mpr htr)]
  exact (ideal_apply _ I).trans (by rw [MonoidHom.comp_apply,he,descended_restrict])

theorem nonprincipal {m : Modulus F} (π : RayClassGroup m →* (L ≃ₐ[F] L))
    (hs : Function.Surjective π) (hne : ∃ σ, χ σ ≠ 1) :
    ¬ (character ((descended χ).comp π)).IsPrincipal := by
  obtain ⟨σ,hσ⟩ := hne
  obtain ⟨z,hz⟩ := hs (AlgEquiv.restrictNormalHom L σ)
  obtain ⟨I,rfl⟩ := idealClass_surjective _ z
  obtain ⟨hi,hcop⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp I.prop)
  intro h
  have he : ideal ((descended χ).comp π) I = 1 := h I hi hcop
  rw [ideal_apply,MonoidHom.comp_apply,hz,descended_restrict] at he
  exact hσ he

end Colmez.Ray
