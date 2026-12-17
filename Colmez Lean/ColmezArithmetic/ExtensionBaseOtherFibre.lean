import ColmezArithmetic.GraphFibre
import New.Derivatives.Vacuum.ConjugateFibre
import Lib.Shimura.Uniformisation.LieExponential

/-!
# Uniformising any conjugate of the specified complex fibre

Transport the given auxiliary projective system by an automorphism of
the complex numbers, using the canonical pullback of the original
integral scheme as the new complex fibre.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] {σ₀ : L →+* ℂ}

omit [NumberField L] in
set_option maxHeartbeats 1200000 in
theorem uniform_at (sm : SmoothOfRelativeDimension n A.hom)
    {J : Type} [Finite J] {N : LineBundle (fibre σ₀ A).left J}
    (hn : N.IsProjEmbedding (fibre σ₀ A).hom)
    (σ : L →+* ℂ) (s : ℂ ≃+* ℂ) (hs : ∀ x, s (σ₀ x) = σ x) :
    Nonempty (Uniformisation (fibre σ A) (Fin n → ℂ)) := by
  let p := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ₀)
  let q := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ)
  have hd : SmoothOfRelativeDimension n (fibre σ A).hom :=
    MorphismProperty.of_isPullback q.isPullback sm
  have hscomp : specMap s.toRingHom ≫ complexBase σ₀ = complexBase σ := by
    simp only [complexBase,← Spec.map_comp,← ofHom_comp]
    congr 2
    exact RingHom.ext fun _ => hs _
  obtain ⟨j,hj,_⟩ := ERH.VacuumDescent.CubicalFibreModel.exists_baseChange_factor
    (specMap s.toRingHom) (complexBase σ₀) hscomp p q
  exact (hn.of_isPullback hj.isPullback).nonempty_uniformisation hd

end Colmez.CMExponential
