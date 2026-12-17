import ColmezArithmetic.GraphCommon
import ColmezArithmetic.ExtensionBasePairFrame

/-!
# A projectively uniformized pair with locally cyclic Lie lattices

All de Rham lines are constructed after finite extension. The conclusion
concerns the original height over the given number field.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E)
    (ρ : E →ₐ[ℚ] K) (ψ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

include ρ in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2200000 in
theorem RealizedHeight.of_projective_frames [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (C : PrimitiveEigen A (fun i => ψ.comp (typeLabel η Φ i)))
    (D : PrimitiveEigen B (fun i => ψ.comp (typeLabel η Φ i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (σ : L →+* ℂ) (hA : CMExponential.Projective (fibre σ A))
    (hB : CMExponential.Projective (fibre σ B))
    (hx : CyclicFrame (fun i => ψ.comp (typeLabel η Φ i)) (lieLattice A C.z))
    (hy : CyclicFrame (fun i => ψ.comp (typeLabel η Φ i)) (lieLattice B D.z)) :
    RealizedHeight η Φ (faltingsHeight A) := by
  obtain ⟨F,_,φ,_,h,k⟩ := CMExponential.common_extensions U V
    (typeDimension_eq η Φ ρ) σ hA hB
  let : Algebra L F := φ.toAlgebra
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  let X := C.hodge sm hi U
  let Y := D.hodge sm' hi V
  have hp : X.Paired Y := C.paired D sm sm' hi U V
  have he := X.extend_height_of_paired φ.toRatAlgHom rfl (typeLabel_injective η Φ) hp hx
  change RealizedHeight η Φ X.height
  rw [← he]
  exact RealizedHeight.of_frames η Φ ρ (φ.toRatAlgHom.comp ψ)
    (A := (Over.pullback (intBase L F)).obj A) (B := (Over.pullback (intBase L F)).obj B)
    (X.extend F).sm (Y.extend F).sm (C.baseChange sm hi U φ) (D.baseChange sm' hi V φ)
    (fun τ => Λ (τ.comp φ)) (fun τ => (U (τ.comp φ)).baseChange φ τ)
    (fun τ => (V (τ.comp φ)).baseChange φ τ) h k
    (X.extend_frame F hx φ.toRatAlgHom rfl)
    (Y.extend_frame F hy φ.toRatAlgHom rfl)

end Colmez
