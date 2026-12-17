import ColmezArithmetic.ExtensionBaseCommon
import ColmezArithmetic.ExtensionBaseDiagonal

/-!
# Realizing the original height with principal projected ideals

After enlarging the field so that both Lie lattices have a generator,
their duals embed in the codifferent line. All diagonal maps pull back,
and the height is unchanged by the extension.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E)
    (ρ : E →ₐ[ℚ] K) (ψ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

include ρ in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3600000 in
theorem RealizedHeight.of_principal [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (C : PrimitiveEigen A (fun i => ψ.comp (typeLabel η Φ i)))
    (D : PrimitiveEigen B (fun i => ψ.comp (typeLabel η Φ i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (σ : L →+* ℂ) (h : (U σ).ExtendDiagonal (V σ)) (k : (V σ).ExtendDiagonal (U σ))
    (hx : CyclicFrame (fun i => ψ.comp (typeLabel η Φ i)) (lieLattice A C.z))
    (hy : CyclicFrame (fun i => ψ.comp (typeLabel η Φ i)) (lieLattice B D.z))
    (px : ∃ b, Generator.Projects (lieLattice A C.z) b)
    (py : ∃ b, Generator.Projects (lieLattice B D.z) b) :
    RealizedHeight η Φ (faltingsHeight A) := by
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  let X := C.hodge sm hi U
  let Y := D.hodge sm' hi V
  have hp : X.Paired Y := C.paired D sm sm' hi U V
  obtain ⟨T,_,_,_,hX,hY⟩ := Generator.global_pair _ X Y hi hx hy px py
  let φ := algebraMap L T
  have lift : ∃ σ' : T →+* ℂ, σ'.comp φ = σ := by
    let := σ.toAlgebra
    let τ : T →ₐ[L] ℂ := IsAlgClosed.lift
    exact ⟨τ.toRingHom,RingHom.ext τ.commutes⟩
  obtain ⟨σ',rfl⟩ := lift
  have he := X.extend_height_of_paired φ.toRatAlgHom rfl (typeLabel_injective η Φ) hp hx
  change RealizedHeight η Φ X.height
  rw [← he]
  exact RealizedHeight.of_extensions η Φ ρ (φ.toRatAlgHom.comp ψ)
    (A := (Over.pullback (intBase L T)).obj A) (B := (Over.pullback (intBase L T)).obj B)
    (X.extend T).sm (Y.extend T).sm (C.baseChange sm hi U φ) (D.baseChange sm' hi V φ)
    (fun τ => Λ (τ.comp φ)) (fun τ => (U (τ.comp φ)).baseChange φ τ)
    (fun τ => (V (τ.comp φ)).baseChange φ τ) σ'
    (CMExponential.baseChange_diagonal φ σ' _ _ h)
    (CMExponential.baseChange_diagonal φ σ' _ _ k)
    (line_of_globalCyclic _ _ _ (X.extend T).fg hX)
    (line_of_globalCyclic _ _ _ (Y.extend T).fg hY)

end Colmez
