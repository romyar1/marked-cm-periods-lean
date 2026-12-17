import ColmezArithmetic.CoherentLifts
import ColmezArithmetic.CompatibleInduction
import ColmezArithmetic.SeparationWeilPairedModel

/-!
# Coherence of a pair of charts with simultaneous conjugate duality
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM
open scoped Classical
namespace Colmez.PairedModel.Data
open Vacuum.Refinement
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A]
    [ModuleObj (𝓞 E) A] {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} {ψ : K →ₐ[ℚ] L}
    (D : Data η Φ ψ A) {σ₀ : L →+* ℂ} {J : Type} [Finite J]
    {N : LineBundle (fibre σ₀ A).left J}

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 320000 in
theorem compatible_of_lifts (hσ : ∀ x, σ₀ (ψ x) = η x)
    (h : (D.first σ₀).PolarizingLine (D.second σ₀) N)
    (h' : ∀ σ, (D.first σ₀).AllLifts (D.second σ₀) (D.first σ) (D.second σ) N) :
    D.model.Compatible := by
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  have d := (D.chart.metrics hi D.first).datum
  have e := (D.chart.metrics hi D.second).datum
  refine ⟨D.eigen,σ₀,hσ,J,inferInstance,N,h.1,h.2.1,D.periods σ₀,D.first σ₀,D.second σ₀,
    d σ₀,e σ₀,?_⟩
  intro σ s hs
  exact ⟨D.periods σ,D.first σ,D.second σ,d σ,e σ,h' σ s hs⟩

end Colmez.PairedModel.Data
