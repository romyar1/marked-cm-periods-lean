import ColmezArithmetic.IdealHeight
import ColmezArithmetic.ExtensionIsogeny

/-!
# Realized heights without a chosen isogeny

The CM dimension and the two lattices come from the charts. It remains
to extend the diagonal maps which respect the period lattices.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] (η : K →ₐ[ℚ] ℂ) (T : EmbeddingType E)
    (ρ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

include ρ in
set_option maxHeartbeats 1500000 in
theorem RealizedHeight.of_extensions [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η T) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η T) B.hom)
    (C : PrimitiveEigen A (fun i => φ.comp (typeLabel η T i)))
    (D : PrimitiveEigen B (fun i => φ.comp (typeLabel η T i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η T) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => φ.comp (typeLabel η T i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => φ.comp (typeLabel η T i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (σ : L →+* ℂ) (h : (U σ).ExtendDiagonal (V σ)) (k : (V σ).ExtendDiagonal (U σ))
    (line : DeRhamLine _ (lieLattice A C.z) C.stable)
    (line' : DeRhamLine _ (lieLattice B D.z) D.stable) :
    RealizedHeight η T (faltingsHeight A) :=
by
  obtain ⟨I,M,hi,hl⟩ := (U σ).ideal_of_extensions (V σ) (typeDimension_eq η T ρ) h k
  exact RealizedHeight.of_ideal η T ρ φ sm sm' C D Λ U V hi M σ hl line line'

end Colmez
