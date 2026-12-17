import ColmezArithmetic.StableIntegral
import ColmezArithmetic.StableJet
import Lib.CM.Colmez.SectionFibreBaseChange

/-!
# A good model of the given variety after a finite extension

Factor the chosen complex point through the image of the number field
and descend the comparison back to the original field. The resulting
generic-fibre isomorphism preserves the full order action.
-/
noncomputable section
open New New.Arakelov New.Variety New.ModelDescent CategoryTheory
open AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    {X : Over (Spec (of M))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    [IsCMField E] {S : EmbeddingType E} {σ : M →+* ℂ}

set_option maxHeartbeats 2500000 in
theorem HasVarietySignature.realization (h : HasVarietySignature X (specMap σ) S) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (φ : M →+* L)
      (B : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 E) B)
      (k : (Over.pullback (specMap φ)).obj X ≅ (Over.pullback (genericBase L)).obj B),
      IsLinear (R := 𝓞 E) k.hom ∧ HasHeight B ∧ faltingsHeight B = typeHeight S := by
  let K := σ.toRatAlgHom.fieldRange
  let i : M ≃ₐ[ℚ] K := AlgEquiv.ofInjectiveField σ.toRatAlgHom
  have : FiniteDimensional ℚ K := Module.Finite.equiv i.toLinearEquiv
  have : NumberField K := NumberField.of_module_finite ℚ K
  let f := specMap i.toAlgHom.toRingHom
  have bf : specMap K.val.toRingHom ≫ f = specMap σ := spMap_comp_eq rfl
  have hp := isGroupBaseChange_counit (O := 𝓞 E) (A := X) (specMap σ)
  obtain ⟨n,e,u,hi,hr,hd,act⟩ := h.uniformisation hp
  obtain ⟨_,hw,_⟩ := factor_linear_base_change _ f bf hp
  obtain ⟨L,_,_,_,_,ρ,B,_,_,j,_,hj,hq,sm⟩ := Stable.integral_model hw hi hr hd u act
  have ht := Stable.integral_type hi hr u act hq sm
  have hh := (CMExponential.projective_complex (Vacuum.Refinement.fibre ρ.toRingHom B)).hasHeight sm
  let φ := (algebraMap K L).comp i.toAlgHom.toRingHom
  have cf : specMap (algebraMap K L) ≫ f = specMap φ := spMap_comp_eq rfl
  obtain ⟨_,hu,_⟩ := isGroupBaseChange_of_pullback_linearIso (D := 𝓞 E)
    (specMap (algebraMap K L)) j
  have hv := isGroupBaseChange_counit (O := 𝓞 E) (A := X) f
  obtain ⟨_,ht',_⟩ := compose_linear_base_changes cf hu hv
  obtain ⟨k,_,hk,_⟩ := section_pullback_linearIso (specMap φ) ht'
  exact ⟨L,inferInstance,inferInstance,φ,B,inferInstance,inferInstance,k.symm,hk,hh,ht.height_eq⟩

end Colmez
