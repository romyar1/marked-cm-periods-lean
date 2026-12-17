import ColmezArithmetic.GoodReadingLine
import ColmezArithmetic.GoodReadingMap
import ColmezArithmetic.OrdinaryFrame

/-!
# Reading the cube, Rosati and theta graph on one transported point
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint

variable {I T R : Type} [Fintype I] [Fintype T]
    {p : ℕ} [Fact p.Prime] {B : CommRingCat} {A : Over (Spec B)}
    {b : B ⟶ of (valRingCp p)} (ξ : ℂ ≃+* ℂ_[p])
    (P : Parameters I T p) (t : disc b T ⟶ A) (U : MvPowerSeries I ℂ)
    (v w : R → I → ℂ_[p]) (q : I → ℂ_[p])

/-- Three complex identities in a common local frame. The integral
scheme point, the chart and the complex comparison field are fixed
throughout. -/
structure ReadsPolarization : Prop where
  origin : U.constantCoeff = 1
  cube : ∃ V, ReadsFrame ξ (triple_zero P.zero) (three t) V ∧ Cube U V
  rosati : ∀ r, ∃ V, ReadsFrame ξ (triple_zero P.zero) (three t) V ∧
    Adjunction U V (scalars ξ.symm.toRingHom (v r)) (scalars ξ.symm.toRingHom (w r))
  graph : ∃ V, ReadsFrame ξ P.zero t V ∧
    U ^ 2 * rescale (scalars ξ.symm.toRingHom q) U =
      V * rescale (1 + scalars ξ.symm.toRingHom q) U

omit [Fintype I] in
theorem scalars_symm (x : I → ℂ_[p]) :
    scalars ξ.toRingHom (scalars ξ.symm.toRingHom x) = x := by
  funext i
  exact ξ.apply_symm_apply _

variable {ξ P t U v w q}

theorem ReadsPolarization.cube_ratio (h : ReadsPolarization ξ P t U v w q) :
    ∃ V, P.Comparison V ∧ Cube (MvPowerSeries.map ξ.toRingHom U) V := by
  obtain ⟨V,hv,hc⟩ := h.cube
  exact ⟨_,hv.smooth,map_cube ξ.toRingHom hc⟩

theorem ReadsPolarization.rosati_ratio (h : ReadsPolarization ξ P t U v w q) (r : R) :
    ∃ V, P.Comparison V ∧ Adjunction (MvPowerSeries.map ξ.toRingHom U) V (v r) (w r) := by
  obtain ⟨V,hv,hc⟩ := h.rosati r
  refine ⟨_,hv.smooth,?_⟩
  simpa only [scalars_symm] using map_adjoint ξ.toRingHom hc

theorem ReadsPolarization.graph_ratio (h : ReadsPolarization ξ P t U v w q) :
    let F := MvPowerSeries.map ξ.toRingHom U
    ∃ V, V.constantCoeff = 1 ∧ V ∈ functions P.u P.zero ∧
      F ^ 2 * rescale q F = V * rescale (1+q) F := by
  obtain ⟨V,hv,hc⟩ := h.graph
  refine ⟨_,hv.smooth.1,hv.smooth.2,?_⟩
  simpa only [scalars_symm] using map_graph ξ.toRingHom hc

end Colmez.Local.FrameReading
