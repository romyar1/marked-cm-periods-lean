import ColmezArithmetic.ExtensionBaseSingle
import ColmezArithmetic.ExtensionBaseDimension

/-!
# CM height from a single projective dual pair

No relative dimensions, primitive coordinates or de Rham data need to
be specified separately. The two abelian schemes have dual exponential
lattices at the given embedding and projective systems on those fibres.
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
theorem RealizedHeight.of_dual_pair [IsCMField E] [IsGalois ℚ K]
    (σ : L →+* ℂ) (Λ : Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ Λ)
    (V : CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))
    (hA : CMExponential.Projective (fibre σ A))
    (hB : CMExponential.Projective (fibre σ B)) :
    RealizedHeight η Φ (faltingsHeight A) :=
  RealizedHeight.of_one_embedding η Φ ρ ψ U.dimension V.dimension σ Λ U V hA hB

end Colmez
