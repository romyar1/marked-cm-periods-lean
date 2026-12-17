import ColmezArithmetic.ExtensionBaseFrameHeight
import ColmezArithmetic.ExtensionBaseGeometric

/-!
# Realizing a projectively uniformized CM height

The two Lie lattices are locally cyclic by the cotangent presentations
of their prime kernels. The field extensions used to construct their
Hodge lines and the integral isogeny preserve the original height.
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
theorem RealizedHeight.of_projective_pair [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (C : PrimitiveEigen A (fun i => ψ.comp (typeLabel η Φ i)))
    (D : PrimitiveEigen B (fun i => ψ.comp (typeLabel η Φ i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (σ : L →+* ℂ) (hA : CMExponential.Projective (fibre σ A))
    (hB : CMExponential.Projective (fibre σ B)) :
    RealizedHeight η Φ (faltingsHeight A) :=
  RealizedHeight.of_projective_frames η Φ ρ ψ sm sm' C D Λ U V σ hA hB
    (C.cyclicFrame (U σ) sm (typeDimension_eq η Φ ρ))
    (D.cyclicFrame (V σ) sm' (typeDimension_eq η Φ ρ))

end Colmez
