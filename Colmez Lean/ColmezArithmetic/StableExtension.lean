import ColmezArithmetic.StableVariety

/-!
# The full CM action may be defined after a finite extension

An integral model of a base change is an integral model of the
original variety after composing the two field embeddings.
-/
noncomputable section
open New New.Arakelov New.Variety New.ModelDescent CategoryTheory
open AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {M L : Type} [Field M] [NumberField M] [Field L] [NumberField L]
    {X : Over (Spec (of M))} [IsAbelianScheme X] {x : ℝ}

omit [NumberField M] [NumberField L] in
set_option maxHeartbeats 1400000 in
theorem IsStableVarietyHeight.descend (φ : M →+* L)
    (h : IsStableVarietyHeight ((Over.pullback (specMap φ)).obj X) x) :
    IsStableVarietyHeight X x := by
  obtain ⟨T,_,_,ψ,B,_,k,hk,hh,he⟩ := h
  have hu := isGroupBaseChange_counit (O := ℤ)
    (A := (Over.pullback (specMap φ)).obj X) (specMap ψ)
  have hv := isGroupBaseChange_counit (O := ℤ) (A := X) (specMap φ)
  have e : specMap ψ ≫ specMap φ = specMap (ψ.comp φ) := spMap_comp_eq rfl
  obtain ⟨_,ht,_⟩ := compose_linear_base_changes e hu hv
  obtain ⟨i,_,hi,_⟩ := section_pullback_addIso _ ht.toInt
  refine ⟨T,inferInstance,inferInstance,ψ.comp φ,B,inferInstance,i.symm ≪≫ k,?_,hh,he⟩
  change IsAdditive (i.inv ≫ k.hom)
  infer_instance

/-- The action and signature over a finite field of definition of
the endomorphisms, with no action on the initial variety required. -/
def PotentialSignature (X : Over (Spec (of M))) [IsAbelianScheme X]
    {E : Type} [Field E] [NumberField E] (S : EmbeddingType E) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (φ : M →+* L) (σ : L →+* ℂ)
    (_ : ModuleObj (𝓞 E) ((Over.pullback (specMap φ)).obj X)),
    HasVarietySignature ((Over.pullback (specMap φ)).obj X) (specMap σ) S

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
    {S : EmbeddingType E} (h : PotentialSignature X S)
include h

omit [NumberField M] in
theorem PotentialSignature.stable : IsStableVarietyHeight X (typeHeight S) := by
  obtain ⟨L,_,_,φ,_,_,hs⟩ := h
  exact hs.stable.descend φ

theorem PotentialSignature.stable_iff : IsStableVarietyHeight X x ↔ x = typeHeight S :=
  ⟨fun hx => hx.unique h.stable,fun hx => hx.symm ▸ h.stable⟩

theorem PotentialSignature.height_eq : varietyHeight X = typeHeight S := h.stable.eq

theorem PotentialSignature.colmez {K : Type} [Field K] [NumberField K] [IsCMField K]
    [IsGalois ℚ K] (avg : YuanZhang K) (ρ : E →ₐ[ℚ] K) (η : K →ₐ[ℚ] ℂ) :
    ((varietyHeight X - Module.finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
      -artinZ K 0 (total (splitType η S)) - conductor K (total (splitType η S)) / 2 := by
  rw [h.height_eq]
  change (stableFaltingsHeight S : ℂ) = artinHeightAt η S
  rw [artinHeightAt_eq_canonical ρ]
  exact ComponentPositive.height_of_mean (IsAlgClosed.lift : K →ₐ[ℚ] Qbar)
    (component_positive IsAlgClosed.lift) compatible_models ((yuanZhang_iff K).mp avg) ρ S

end Colmez
