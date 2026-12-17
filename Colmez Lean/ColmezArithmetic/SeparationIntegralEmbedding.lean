import ColmezArithmetic.StageMeans

/-!
# Simultaneous choices of embeddings at a marked stage

Choose the distinguished complex embedding by extending the splitting
field embedding along the actual structural map of the model. For
a normal enlargement, containment of the requested coefficients in
its normal closure already supplies the compatible coefficient map.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.CMModel
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [IsCMField E] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (B : CMModel η S)

omit [IsCMField E] in
theorem marked_embedding : ∃ σ : B.L →+* ℂ, ∀ y, σ (B.φ y) = η y := by
  let := B.φ.toAlgebra
  let := η.toAlgebra
  have : IsScalarTower ℚ K B.L := IsScalarTower.of_algebraMap_eq' B.φ.comp_algebraMap.symm
  let f : B.L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom,fun y => f.commutes y⟩

variable (F : IntermediateField ℚ ℂ) (σ : B.L →+* ℂ)

omit [IsCMField E] in
theorem cover_of_embedding [Normal ℚ F] (ι : F →ₐ[ℚ] B.L) :
    ∃ κ : F →ₐ[ℚ] B.L, ∀ y : F, σ (κ y) = y := by
  let f := σ.toRatAlgHom.comp ι
  let e := Normal.algHomEquivAut ℚ ℂ F f
  refine ⟨ι.comp e.symm.toAlgHom,fun y => ?_⟩
  have h : (↑(e (e.symm y)) : ℂ) = σ (ι (e.symm y)) :=
    AlgHom.restrictNormal_commutes f F (e.symm y)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

omit [IsCMField E] in
theorem cover_of_closure [Normal ℚ B.L] (hf : F ≤ galoisClosureC B.L) :
    ∃ κ : F →ₐ[ℚ] B.L, ∀ y : F, σ (κ y) = y := by
  let := σ.toRatAlgHom.toAlgebra
  have : IsScalarTower ℚ B.L ℂ :=
    IsScalarTower.of_algebraMap_eq' σ.toRatAlgHom.comp_algebraMap.symm
  have h : F ≤ σ.toRatAlgHom.fieldRange := by
    refine hf.trans ?_
    rw [galoisClosureC_eq_iSup_fieldRange]
    refine iSup_le fun τ => ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨τ.toRatAlgHom.restrictNormal B.L x,?_⟩
    exact AlgHom.restrictNormal_commutes τ.toRatAlgHom B.L x
  let e := AlgEquiv.ofInjectiveField σ.toRatAlgHom
  let i := IntermediateField.inclusion h
  exact ⟨e.symm.toAlgHom.comp i,fun y => congrArg Subtype.val (e.apply_symm_apply (i y))⟩

omit [IsCMField E] in
theorem marked_cover [Normal ℚ B.L] (hf : F ≤ galoisClosureC B.L) :
    ∃ (σ : B.L →+* ℂ) (κ : F →ₐ[ℚ] B.L),
      (∀ y, σ (B.φ y) = η y) ∧ ∀ y : F, σ (κ y) = y := by
  obtain ⟨τ,hτ⟩ := B.marked_embedding
  obtain ⟨κ,hκ⟩ := B.cover_of_closure F τ hf
  exact ⟨τ,κ,hτ,hκ⟩

end Colmez.CMModel
