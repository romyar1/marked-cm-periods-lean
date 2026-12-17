import ColmezArithmetic.SeparationWeilPairedFamily
import ColmezArithmetic.SeparationWeilPreparation
import ColmezArithmetic.ExtensionBaseGeometric

/-!
# Conjugates and the primitive lattice of the prepared model

The original exponential determines a cyclic frame on the integral
chart. The same frame serves for both members of the dual pair.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM
open scoped Classical
namespace Colmez.PairedModel.Preparation
attribute [local instance 2000] New.instModuleObjInt
open Vacuum.Refinement ERH.VacuumDescent.CubicalFibreModel
variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (P : Preparation η S)
local notation "t₀" => P.T.val.toRingHom

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2700000 in
theorem exists_data (ρ : E →ₐ[ℚ] K)
    {J : Type} [Finite J] {N : LineBundle (Vacuum.Refinement.fibre t₀ P.A).left J}
    (hn : N.IsProjEmbedding (Vacuum.Refinement.fibre t₀ P.A).hom) (hp : N.picClass.ParallelogramLaw)
    (s : (P.T →+* ℂ) → ℂ ≃+* ℂ) (hs : ∀ σ x, s σ (t₀ x) = σ x) :
    letI := P.actionA
    ∃ D : Data η S P.ψ P.A, D.chart = P.P ∧ (D.first t₀).u = P.U.u ∧
      (D.second t₀).u = P.U.u ∧
      ∀ σ, σ ≠ t₀ → IsConjDualPair (σ₀ := P.T.val.toRingHom.comp (algebraMap (𝓞 P.T) P.T))
        (σ := σ.comp (algebraMap (𝓞 P.T) P.T)) (s σ) N
        (projection t₀ P.A) (projection t₀ P.A) (projection σ P.A) (projection σ P.A)
        P.U.uniform P.U.uniform (D.first σ).uniform (D.second σ).uniform := by
  let := P.actionA
  have hd := typeDimension_eq η S ρ
  exact PairedModel.exists_data η S P.ψ hd P.smooth P.P
    (P.P.cyclicFrame P.U P.smooth hd) P.U P.dual hn hp s hs

end Colmez.PairedModel.Preparation
