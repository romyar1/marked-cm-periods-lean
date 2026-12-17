import ColmezArithmetic.SeparationRefineReading
import ColmezArithmetic.SeparationRefineScalar
import ColmezArithmetic.SeparationIntegralPrincipal

/-!
# The trace-one graph on the principalized marked model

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

abbrev graph :=
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  ratio P.line s.traceScalar

abbrev point (z : TorusSpace s.L) :=
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  (P.R.chart.e z).left

abbrev value (z : TorusSpace s.L) (i : P.I) :=
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  P.R.F.value z i

theorem value_zero : P.value 0 P.k = 1 := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact P.R.rigid

set_option maxHeartbeats 1250000 in
theorem covers :
    let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    P.R.chart.Covers := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact P.R.chart.covers_of_axes (B.exponential h σ₀) _ _ _ (s.direction_ne M B g σ₀) P.R.onAxes

set_option maxHeartbeats 1250000 in
theorem equivariant :
    let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    P.R.chart.Equivariant := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  refine P.R.chart.equivariant_of_axes (B.exponential h σ₀) _ _ _
    (s.direction_ne M B g σ₀) P.R.onAxes ?_
  intro v z
  exact (P.marked _).trans (AlgHom.congr_fun (s.index_spec M B v) (z : s.L))

set_option maxHeartbeats 1850000 in
theorem trace_frame (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) :
    ∃ u, P.graph.IsFrame u := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have pol := polarized_integral (B := B.C) (ofBasis P.line P.basis) σ₀ (E := s.L) P.polarized
  exact LineBundle.exists_isFrame_of_picClass_eq_zero
    (P.R.chart.ratio_trivial P.R.F s.traceScalar P.covers P.equivariant P.R.automorphy
      pol.1 pol.2 s.traceScalar_trace (s.traceScalar_eq hj))

set_option maxHeartbeats 1250000 in
theorem trace_inside (i : P.I) (hi : LandsIn (P.point 0) (P.line.opens i)) :
    LandsIn (P.point 0) (P.graph.opens (ratioIndex i)) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact P.R.chart.ratio_at_zero s.traceScalar i hi

set_option maxHeartbeats 1850000 in
theorem trace_reading (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {u : ((P.I × P.I × P.I) × (P.I × P.I) × P.I) → PointFn B.C.A.left}
    (hu : P.graph.IsFrame u) (i : P.I) (hi : LandsIn (P.point 0) (P.line.opens i))
    (z : TorusSpace s.L) (hz : LandsIn (P.point z) (P.graph.opens (ratioIndex i))) :
    u (ratioIndex i) (of ℂ) (P.point z) * P.value (z + diagonal s.traceScalar z) i *
        (P.value 0 i * P.value 0 i) =
      u (ratioIndex i) (of ℂ) (P.point 0) *
        (P.value z i * P.value z i * P.value (diagonal s.traceScalar z) i) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact P.R.chart.ratio_reading P.R.F s.traceScalar P.covers P.equivariant P.R.automorphy
    s.traceScalar_trace (s.traceScalar_eq hj) hu i hi z hz

end Colmez.ChosenBottom.Stage.PrincipalFrames
