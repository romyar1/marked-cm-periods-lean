import ColmezArithmetic.StageSignedModel
import ColmezArithmetic.TateNative
import ColmezArithmetic.SeparationWeilFamily

/-!
# The original polarization from a family of conjugate period data

The integral line is marked by the same complex uniformization as the
first member of the family. This fixes both the characteristic and the
starting chart for the comparison at all conjugate embeddings.
-/
noncomputable section
open New New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Refinement Vacuum.Poincare
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)

set_option synthInstance.maxHeartbeats 360000 in
set_option maxHeartbeats 4200000 in
theorem polarized_of_family :
    letI := s.weil.some.data
    ∀ (P : s.WeilPrepared M) (F : P.Family),
      letI := PairedModel.Preparation.actionQ P
      letI := PairedModel.Preparation.actionA P
      (∀ (law : P.fibre.M.picClass.ParallelogramLaw),
        SignedAxes (ofParallelogram P.A P.fibre.M P.fibre.r P.fibre.rigid law)
          P.T.val.toRingHom s.L
          (s.firstPoint M F.D.model F.D.fock P.T.val.toRingHom F.D.eigen) →
        (ratio P.fibre.M (characteristic s.L)).picClass = 0 →
        ∀ σ : P.T →+* ℂ, σ ≠ P.T.val.toRingHom →
          s.ConjugateAt M F.D.model F.D.fock P.T.val.toRingHom F.D.eigen
            P.fibre.rigid law (F.aut σ)) →
      s.PolarizedAt M F.D.model := by
  let : WeilData s.L := s.weil.some.data
  intro P F
  let := PairedModel.Preparation.actionQ P
  let := PairedModel.Preparation.actionA P
  intro transport
  have law : P.fibre.M.picClass.ParallelogramLaw := by
    apply Change.symmetric_of_marked (complexMap_injective P.T.val.toRingHom) P.fibre.cartesian
    rw [Pic.pull_picClass,P.fibre.marked]
    exact P.signed.parallelogram
  have proj := s.family_projection M P F
  obtain ⟨native,graph⟩ := s.original_chart M F.D.model F.D.fock P.T.val.toRingHom F.D.eigen
    P.fibre.rigid law P.compatible P.fibre.cartesian P.signed P.lat P.fibre.marked proj
  refine s.polarized_of_signed M F.D.model F.D.fock P.T.val.toRingHom F.D.eigen P.fibre.rigid
    law P.compatible P.projective P.fibre.cartesian P.signed P.lat P.fibre.marked proj ?_
  exact fun σ hσ => ⟨F.aut σ,RingHom.ext (F.compatible σ),transport law native graph σ hσ⟩

end Colmez.ChosenBottom.Stage
