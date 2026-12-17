import ColmezArithmetic.ExtensionBasePairLine
import ColmezArithmetic.ExtensionBaseProjects

/-!
# Realizing heights using local cyclicity

The projected coordinate ideals of the two Lie lattices are made principal
simultaneously. The prescribed extension of each diagonal map remains
valid at the given complex embedding of the larger field.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K : Type} {L : IntermediateField ℚ ℂ} [Field E] [NumberField E] [Field K] [NumberField K]
    [NumberField L] (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E)
    (ρ : E →ₐ[ℚ] K) (ψ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

include ρ in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3600000 in
theorem RealizedHeight.of_frames [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (C : PrimitiveEigen A (fun i => ψ.comp (typeLabel η Φ i)))
    (D : PrimitiveEigen B (fun i => ψ.comp (typeLabel η Φ i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (h : (U L.val.toRingHom).ExtendDiagonal (V L.val.toRingHom))
    (k : (V L.val.toRingHom).ExtendDiagonal (U L.val.toRingHom))
    (hx : CyclicFrame (fun i => ψ.comp (typeLabel η Φ i)) (lieLattice A C.z))
    (hy : CyclicFrame (fun i => ψ.comp (typeLabel η Φ i)) (lieLattice B D.z)) :
    RealizedHeight η Φ (faltingsHeight A) := by
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  let X := C.hodge sm hi U
  let Y := D.hodge sm' hi V
  have hp : X.Paired Y := C.paired D sm sm' hi U V
  obtain ⟨T,_,hLT,px,py⟩ := Generator.principal_pair X Y hx hy
  let := (IntermediateField.inclusion hLT).toAlgebra
  let φ := algebraMap L T
  let σ' := T.val.toRingHom
  have he := X.extend_height_of_paired φ.toRatAlgHom rfl (typeLabel_injective η Φ) hp hx
  change RealizedHeight η Φ X.height
  rw [← he]
  exact RealizedHeight.of_principal η Φ ρ (φ.toRatAlgHom.comp ψ)
    (A := (Over.pullback (intBase L T)).obj A) (B := (Over.pullback (intBase L T)).obj B)
    (X.extend T).sm (Y.extend T).sm (C.baseChange sm hi U φ) (D.baseChange sm' hi V φ)
    (fun τ => Λ (τ.comp φ)) (fun τ => (U (τ.comp φ)).baseChange φ τ)
    (fun τ => (V (τ.comp φ)).baseChange φ τ) σ'
    (CMExponential.baseChange_diagonal φ σ' _ _ h)
    (CMExponential.baseChange_diagonal φ σ' _ _ k)
    (X.extend_frame T hx φ.toRatAlgHom rfl)
    (Y.extend_frame T hy φ.toRatAlgHom rfl) px py

end Colmez
