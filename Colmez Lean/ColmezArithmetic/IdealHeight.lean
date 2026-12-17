import ColmezArithmetic.IdealDegree
import ColmezArithmetic.PresentedPair

/-!
# A scheme height from integral CM multiplications

The input at a single complex embedding identifies the lifted lattice
inclusion with IJ ⊆ J. All degrees and local factorizations are derived.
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
theorem RealizedHeight.of_ideal
    (sm : SmoothOfRelativeDimension (typeDimension η T) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η T) B.hom)
    (C : PrimitiveEigen A (fun i => φ.comp (typeLabel η T i)))
    (D : PrimitiveEigen B (fun i => φ.comp (typeLabel η T i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η T) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => φ.comp (typeLabel η T i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => φ.comp (typeLabel η T i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    {I : Ideal (𝓞 E)} (hi : I ≠ ⊥) (M : IdealMaps I A B)
    (σ : L →+* ℂ) (lift : IdealLift (U σ) (V σ) I (M.forward I.subtype))
    (line : DeRhamLine _ (lieLattice A C.z) C.stable)
    (line' : DeRhamLine _ (lieLattice B D.z) D.stable) :
    RealizedHeight η T (faltingsHeight A) :=
  ⟨ρ,L,inferInstance,inferInstance,φ,
    { A := A, B := B, sm := sm, sm' := sm', C := C, D := D, Λ := Λ, U := U, U' := V,
      isogeny := M.of_lift (U σ) (V σ) hi lift, line := line, line' := line' },rfl⟩

end Colmez
