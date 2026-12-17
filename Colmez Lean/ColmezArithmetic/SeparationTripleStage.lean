import ColmezArithmetic.SeparationTripleReading
import ColmezArithmetic.SeparationRefineStage

/-!
# The cubical and Rosati frames on the marked integral model

Construct the algebraic trivialization and its normalized complex
reading. The local index of the original line remains arbitrary.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {h : B.Eigenchart}
    (P : s.PrincipalFrames M B g σ₀ h)

abbrev cube := cubeLine P.line

abbrev rosati (t : 𝓞 s.L) :=
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  rosatiLine P.line t (star t)

abbrev triplePoint (z : Fin 3 → TorusSpace s.L) :=
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  (tripleMap P.R.chart.e z).left

set_option maxHeartbeats 1950000 in
theorem cube_frame : ∃ u, P.cube.IsFrame u := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have pol := polarized_integral (B := B.C) (ofBasis P.line P.basis) σ₀ (E := s.L) P.polarized
  exact LineBundle.exists_isFrame_of_picClass_eq_zero
    (P.R.chart.cube_trivial P.R.F P.covers P.R.automorphy pol.1)

set_option maxHeartbeats 1250000 in
theorem rosati_frame (t : 𝓞 s.L) : ∃ u, (P.rosati t).IsFrame u := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have pol := polarized_integral (B := B.C) (ofBasis P.line P.basis) σ₀ (E := s.L) P.polarized
  exact LineBundle.exists_isFrame_of_picClass_eq_zero
    (rosati_class P.line t (star t) (pol.2 t _ _))

set_option maxHeartbeats 1950000 in
theorem cube_reading
    {u : (((P.I × P.I) × P.I) × P.I) × (((P.I × P.I) × P.I) × P.I) →
      PointFn (Triple B.C.A).left}
    (hu : P.cube.IsFrame u) (i : P.I) (hi : LandsIn (P.point 0) (P.line.opens i))
    (z : Fin 3 → TorusSpace s.L) (hz : LandsIn (P.triplePoint z) (P.cube.opens (cubeIndex i))) :
    u (cubeIndex i) (of ℂ) (P.triplePoint 0) *
      (P.value (z 0 + z 1 + z 2) i * P.value (z 0) i * P.value (z 1) i * P.value (z 2) i) =
    u (cubeIndex i) (of ℂ) (P.triplePoint z) *
      (P.value (z 0 + z 1) i * P.value (z 0 + z 2) i * P.value (z 1 + z 2) i * P.value 0 i) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact P.R.chart.cube_reading P.R.F P.covers P.R.automorphy hu i hi z hz

set_option maxHeartbeats 1950000 in
theorem rosati_reading (t : 𝓞 s.L)
    {u : ((P.I × P.I) × P.I) × ((P.I × P.I) × P.I) → PointFn (Triple B.C.A).left}
    (hu : (P.rosati t).IsFrame u) (i : P.I) (hi : LandsIn (P.point 0) (P.line.opens i))
    (z : Fin 3 → TorusSpace s.L)
    (hz : LandsIn (P.triplePoint z) ((P.rosati t).opens (rosatiIndex i))) :
    u (rosatiIndex i) (of ℂ) (P.triplePoint 0) *
      (P.value (diagonal t (z 0) + z 1) i * P.value (z 0) i * P.value (diagonal (star t) (z 1)) i) =
    u (rosatiIndex i) (of ℂ) (P.triplePoint z) *
      (P.value (z 0 + diagonal (star t) (z 1)) i * P.value (diagonal t (z 0)) i * P.value (z 1) i) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact P.R.chart.rosati_reading P.R.F P.covers P.R.automorphy P.equivariant t hu i hi z hz

end Colmez.ChosenBottom.Stage.PrincipalFrames
