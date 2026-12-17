/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugateWeilChart.lean, lines 57–73,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import New.Derivatives.Vacuum.MarkedCMConjugation

/-!
# Period coordinates on a conjugate fibre before choosing a Weil datum
-/

noncomputable section
namespace Colmez.Vacuum

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

/-- A compatible period presentation. No compatibility with a preassigned labelling
of the torsion points is required. -/
structure IdealPeriods {K : Type} [Field K] (M : CubicalFibreModel (Spec (of (𝓞 K))))
    (E : Type) [Field E] [CMType E] [ModuleObj (𝓞 E) M.group]
    (η : K →+* ℂ) (ρ : ℂ ≃+* ℂ) where
  uniformisation : Uniformisation ((Over.pullback (complexBase η)).obj M.group)
    (InfinitePlace E → ℂ)
  vector : InfinitePlace E → ℂ
  idele : (𝔸f E)ˣ
  vector_ne : ∀ i, vector i ≠ 0
  cm : ∀ (a : 𝓞 E) x, markedExpMap (M := M) uniformisation
    (fun i ↦ ρ (Φ i (a : E)) * x i) = a • markedExpMap uniformisation x
  periods : ∀ z, z ∈ uniformisation.lattice ↔
    ∃ a : E, idele.inv * algebraMap E (𝔸f E) a ∈ Ô E ∧
      z = fun i ↦ ρ (Φ i a) * vector i

end Colmez.Vacuum
