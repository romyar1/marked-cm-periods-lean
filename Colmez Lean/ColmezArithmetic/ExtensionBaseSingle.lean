import ColmezArithmetic.ExtensionBaseConjugate
import ColmezArithmetic.ExtensionBaseUniformHeight

/-!
# Realizing a CM height from one dual pair of complex fibres

The two projective systems, the period lattice and the two equivariant
exponentials are specified at one embedding of the original base field.
All conjugate period data, integral charts, isogenies and Hodge lines
are constructed from those inputs.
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
set_option maxHeartbeats 1800000 in
theorem RealizedHeight.of_one_embedding [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (σ : L →+* ℂ) (Λ : Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ Λ)
    (V : CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))
    (hA : CMExponential.Projective (fibre σ A))
    (hB : CMExponential.Projective (fibre σ B)) :
    RealizedHeight η Φ (faltingsHeight A) := by
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  choose Γ₀ h₁ h₂ using U.conjugate_pair V hi sm sm' hA hB
  exact RealizedHeight.of_projective_exponentials η Φ ρ ψ sm sm' Γ₀
    (fun τ => (h₁ τ).some) (fun τ => (h₂ τ).some) σ hA hB

end Colmez
