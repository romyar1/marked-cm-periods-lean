import ColmezArithmetic.ExtensionBaseModel
import ColmezArithmetic.ExtensionBaseDeRham

/-!
# Realization at the original height after a field extension

The transported global de Rham lines provide a presentation in the same
sense as the one used by the geometric and analytic comparison theorems.
Only the diagonal morphisms are required over the larger number field.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K L T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [Field T] [NumberField T]

section
variable {n : ℕ} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [α : ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {Λ : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (C : PrimitiveEigen A e) (sm : SmoothOfRelativeDimension n A.hom)
    (hi : Function.Injective e) (U : ∀ σ, CMExponential A e σ (Λ σ)) (φ : L →+* T)

set_option maxHeartbeats 1000000 in
def PrimitiveEigen.baseChange :
    letI := φ.toAlgebra
    PrimitiveEigen ((Over.pullback (intBase L T)).obj A) (fun i => φ.toRatAlgHom.comp (e i)) := by
  let : Algebra L T := φ.toAlgebra
  let X := C.hodge sm hi U
  let h₁ : ModuleObj (𝓞 E) X.A := α
  exact { V := (X.extend T).V
          z := (X.extend T).z
          chart := X.extend_eigenchart φ C.chart
          primitive := fun i => X.extend_primitive T (C.primitive i) }

set_option maxHeartbeats 1100000 in
theorem PrimitiveEigen.baseChange_line (line : DeRhamLine _ (lieLattice A C.z) C.stable) :
    letI := φ.toAlgebra
    let C' := C.baseChange sm hi U φ
    DeRhamLine _ (lieLattice ((Over.pullback (intBase L T)).obj A) C'.z) C'.stable := by
  let : Algebra L T := φ.toAlgebra
  let X := C.hodge sm hi U
  exact X.extend_line φ.toRatAlgHom rfl line (C.baseChange sm hi U φ).stable

end
variable (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (ρ : E →ₐ[ℚ] K) (ψ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [α : ModuleObj (𝓞 E) A] [β : ModuleObj (𝓞 E) B]

include ρ in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3600000 in
theorem RealizedHeight.of_extensions_after_baseChange [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (C : PrimitiveEigen A (fun i => ψ.comp (typeLabel η Φ i)))
    (D : PrimitiveEigen B (fun i => ψ.comp (typeLabel η Φ i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (φ : L →+* T) (σ' : T →+* ℂ)
    (h : ((U (σ'.comp φ)).baseChange φ σ').ExtendDiagonal ((V (σ'.comp φ)).baseChange φ σ'))
    (k : ((V (σ'.comp φ)).baseChange φ σ').ExtendDiagonal ((U (σ'.comp φ)).baseChange φ σ'))
    (line : DeRhamLine _ (lieLattice A C.z) C.stable)
    (line' : DeRhamLine _ (lieLattice B D.z) D.stable) :
    RealizedHeight η Φ (faltingsHeight A) := by
  let : Algebra L T := φ.toAlgebra
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  let X := C.hodge sm hi U
  let Y := D.hodge sm' hi V
  have hp : X.Paired Y := C.paired D sm sm' hi U V
  have hf := frame_of_line _ _ C.stable X.fg line C.primitive
  have he := X.extend_height_of_paired φ.toRatAlgHom rfl (typeLabel_injective η Φ) hp hf
  change RealizedHeight η Φ X.height
  rw [← he]
  exact RealizedHeight.of_extensions η Φ ρ (φ.toRatAlgHom.comp ψ)
    (A := (Over.pullback (intBase L T)).obj A) (B := (Over.pullback (intBase L T)).obj B)
    (X.extend T).sm (Y.extend T).sm (C.baseChange sm hi U φ) (D.baseChange sm' hi V φ)
    (fun σ => Λ (σ.comp φ)) (fun σ => (U (σ.comp φ)).baseChange φ σ)
    (fun σ => (V (σ.comp φ)).baseChange φ σ) σ' h k
    (C.baseChange_line sm hi U φ line) (D.baseChange_line sm' hi V φ line')

end Colmez
