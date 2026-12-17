import ColmezArithmetic.ExtensionBaseCharts
import ColmezArithmetic.ExtensionBaseHeightTheorem

/-!
# The height of two dual projectively uniformized CM schemes

The input consists of smooth integral models, equivariant exponentials
with prescribed dual period lattices, and projective systems at one
complex embedding. All charts, cyclicity, Hodge lines and isogeny data
are constructed over finite extensions of the original field.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (ρ : E →ₐ[ℚ] K)

section
variable {L : IntermediateField ℚ ℂ} [NumberField L] (ψ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

include ρ in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3600000 in
theorem RealizedHeight.of_dual_exponentials [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (h : (U L.val.toRingHom).ExtendDiagonal (V L.val.toRingHom))
    (k : (V L.val.toRingHom).ExtendDiagonal (U L.val.toRingHom)) :
    RealizedHeight η Φ (faltingsHeight A) := by
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  obtain ⟨T,_,hLT,⟨C⟩,⟨D⟩⟩ := CMExponential.charts (U L.val.toRingHom)
    (V L.val.toRingHom) sm sm' hi
  let φ := IntermediateField.inclusion hLT
  let := φ.toAlgebra
  let b := intBase L T
  let f := φ.toRingHom
  let σ := T.val.toRingHom
  have hX : SmoothOfRelativeDimension (typeDimension η Φ) ((Over.pullback b).obj A).hom :=
    MorphismProperty.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 E) (A := A) b).isPullback sm
  have hY : SmoothOfRelativeDimension (typeDimension η Φ) ((Over.pullback b).obj B).hom :=
    MorphismProperty.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 E) (A := B) b).isPullback sm'
  rw [← CMExponential.height_pullback U sm (T := T)]
  exact RealizedHeight.of_frames η Φ ρ (φ.comp ψ)
    (A := (Over.pullback b).obj A) (B := (Over.pullback b).obj B) hX hY C D
    (fun τ => Λ (τ.comp f)) (fun τ => (U (τ.comp f)).baseChange f τ)
    (fun τ => (V (τ.comp f)).baseChange f τ)
    (CMExponential.baseChange_diagonal f σ _ _ h)
    (CMExponential.baseChange_diagonal f σ _ _ k)
    (C.cyclicFrame ((U (σ.comp f)).baseChange f σ) hX (typeDimension_eq η Φ ρ))
    (D.cyclicFrame ((V (σ.comp f)).baseChange f σ) hY (typeDimension_eq η Φ ρ))

end

variable {L : Type} [Field L] [NumberField L] (ψ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

include ρ in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2600000 in
theorem RealizedHeight.of_projective_exponentials [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (σ : L →+* ℂ) (hA : CMExponential.Projective (fibre σ A))
    (hB : CMExponential.Projective (fibre σ B)) :
    RealizedHeight η Φ (faltingsHeight A) := by
  obtain ⟨F,_,φ,_,h,k⟩ := CMExponential.common_extensions U V
    (typeDimension_eq η Φ ρ) σ hA hB
  let : Algebra L F := φ.toAlgebra
  let b := intBase L F
  rw [← CMExponential.height_pullback U sm (T := F)]
  exact RealizedHeight.of_dual_exponentials η Φ ρ (φ.toRatAlgHom.comp ψ)
    (A := (Over.pullback b).obj A) (B := (Over.pullback b).obj B)
    (MorphismProperty.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 E) (A := A) b).isPullback sm)
    (MorphismProperty.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 E) (A := B) b).isPullback sm')
    (fun τ => Λ (τ.comp φ)) (fun τ => (U (τ.comp φ)).baseChange φ τ)
    (fun τ => (V (τ.comp φ)).baseChange φ τ) h k

end Colmez
