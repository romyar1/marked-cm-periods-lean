import ColmezArithmetic.SeparationWeilPolarizing
import ColmezArithmetic.SeparationWeilCompatible
import ColmezArithmetic.StageFamilyModel
import ColmezArithmetic.ConjFamily

/-!
# A fixed projective polarization on the two initial period systems

The signed chart identifies the Riemann form of precisely the class
used to conjugate the period family. Both period systems at the marked
embedding give the prescribed complex points.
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

set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4500000

theorem family_polarizing_line :
    letI := s.weil.some.data
    ∀ (P : s.WeilPrepared M) (F : P.Family),
      letI := PairedModel.Preparation.actionA P
      (F.D.first P.T.val.toRingHom).PolarizingLine (F.D.second P.T.val.toRingHom) F.N := by
  let : WeilData s.L := s.weil.some.data
  intro P F
  let : Finite F.J := F.finiteJ
  let := PairedModel.Preparation.actionQ P
  let := PairedModel.Preparation.actionA P
  have law : P.fibre.M.picClass.ParallelogramLaw := by
    apply Change.symmetric_of_marked (complexMap_injective P.T.val.toRingHom) P.fibre.cartesian
    rw [Pic.pull_picClass,P.fibre.marked]
    exact P.signed.parallelogram
  have proj := s.family_projection M P F
  obtain ⟨native,_⟩ := s.original_chart M F.D.model F.D.fock P.T.val.toRingHom F.D.eigen
    P.fibre.rigid law P.compatible P.fibre.cartesian P.signed P.lat P.fibre.marked proj
  have ht := s.native_prepared M P F law native
  have he := CMExponential.uniform_of_point F.first
  rw [← he] at ht
  let Y := ofParallelogram P.A P.fibre.M P.fibre.r P.fibre.rigid law
  let : ModuleObj (𝓞 s.L) Y.group := P.actionA
  exact CMExponential.polarizing_of_signed (M := Y) (F.D.first P.T.val.toRingHom)
    (F.D.second P.T.val.toRingHom) P.b ht (F.first.trans F.second.symm) F.emb F.par F.cls

end Colmez.ChosenBottom.Stage
