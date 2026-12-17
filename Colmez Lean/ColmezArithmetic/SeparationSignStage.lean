import ColmezArithmetic.SeparationSignAxes
import ColmezArithmetic.SeparationIntegralPrincipal

/-!
# Transporting the metric on the marked scheme

A Tate marking only involves the period lattice and division points
of the fixed exponential. The sign at the target embedding is forced
by the signed frame at the original embedding.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

abbrev FibreMetric (H : IntegralSection B.C.A) (σ : B.L →+* ℂ) :=
  @Gaussian s.L s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    (inferInstance : Field s.L) (inferInstance : CMType s.L) _ _ _ _ B.C σ
    B.isogeny.action _ _ (B.exponential h σ) (s.markedAxes M B) _ (s.direction_ne M B g σ) H

set_option maxHeartbeats 1250000 in
structure TateMarking (ρ : ℂ ≃+* ℂ) where
  T : Tate s.L ρ
  p : BottomFactor a.F
  norm : T.t = algebraMap a.F s.L p.t
  minimal : p.Minimal
  periods :
    let _ := T.weil s.units_for_tate
    let σ := (ρ : ℂ →+* ℂ).comp σ₀
    ∀ z, Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular σ)
      (s.direction_ne M B g σ) z ∈ B.expLattice h σ ↔ z ∈ realLattice (Fibre s.L ρ) Unit
  division :
    let _ := T.weil s.units_for_tate
    let σ := (ρ : ℂ →+* ℂ).comp σ₀
    ∀ (N : ℕ) (hN : N ≠ 0),
      (@axisMap (Fibre s.L ρ) (inferInstance : Field (Fibre s.L ρ))
        (inferInstance : CMType (Fibre s.L ρ)) _ _ _ _ B.C σ B.isogeny.action _ _
        (B.exponential h σ) _ (places s.L ρ).symm (s.markedAxes M B) _
        (s.direction_ne M B g σ) (halfPoint N (divisionGenerator (Fibre s.L ρ) hN))).left =
      specMap (ρ : ℂ →+* ℂ) ≫
        (@axisMap s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
          _ _ _ _ B.C σ₀ B.isogeny.action _ _ (B.exponential h σ₀) _ (Equiv.refl _) (s.markedAxes M B) _
          (s.direction_ne M B g σ₀) (halfPoint N (divisionGenerator s.L hN))).left

variable {s M B g σ₀ h} {H : IntegralSection B.C.A} {k : H.I}
    (R : s.OriginFrame M B g σ₀ h H k)
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (pol : let _ := B.isogeny.action
           H.Polarized (B := B.C) σ₀ s.L)

include marked in
omit W in
theorem origin_axis (v : InfinitePlace s.L) (z : 𝓞 s.L) :
    σ₀ (B.φ (B.τ (s.markedAxes M B v) (z : s.L))) = Φ v z :=
  (marked _).trans (AlgHom.congr_fun (s.index_spec M B v) (z : s.L))

include R marked pol in
set_option maxHeartbeats 1750000 in
theorem OriginFrame.graph_trivial :
    let _ := B.isogeny.action
    (ratio H.bundle (characteristic s.L)).picClass = 0 := by
  let _ := B.isogeny.action
  have hp := polarized_integral (B := B.C) H σ₀ (E := s.L) pol
  have hc := R.chart.covers_of_axes (B.exponential h σ₀) _ _ _ (s.direction_ne M B g σ₀) R.onAxes
  have ha := R.chart.equivariant_of_axes (B.exponential h σ₀) _ _ _
    (s.direction_ne M B g σ₀) R.onAxes (origin_axis marked)
  exact R.chart.ratio_trivial R.F _ hc ha R.automorphy hp.1 hp.2 (characteristic_trace s.L) rfl

variable {ρ : ℂ ≃+* ℂ} (Q : s.TateMarking M B g σ₀ h ρ)

include R marked pol in
set_option maxHeartbeats 1650000 in
theorem TateMarking.graph_trivial :
    let _ := B.isogeny.action
    let _ := Q.T.weil s.units_for_tate
    (ratio H.bundle (characteristic (Fibre s.L ρ))).picClass = 0 := by
  let _ := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  have hp := polarized_integral (B := B.C) H σ₀ (E := s.L) pol
  obtain ⟨d,hd,he⟩ := tate_shift Q.T s.units_for_tate
  change (ratio H.bundle (show 𝓞 s.L from characteristic (Fibre s.L ρ))).picClass = _
  rw [he,ratio_shift _ d _ hp.1 hd (hp.2 d _ _)]
  exact R.graph_trivial marked pol

set_option maxHeartbeats 1900000 in
def TateMarking.transport (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (pol : let _ := B.isogeny.action
           H.Polarized (B := B.C) σ₀ s.L)
    (G : s.FibreMetric M B g h H ((ρ : ℂ →+* ℂ).comp σ₀)) :
    s.LineTransport M B g σ₀ h R ρ := by
  let _ := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  let σ := (ρ : ℂ →+* ℂ).comp σ₀
  have ha (v : InfinitePlace (Fibre s.L ρ)) (z : 𝓞 (Fibre s.L ρ)) :
      σ (B.φ (B.τ (s.markedAxes M B ((places s.L ρ).symm v)) (z : Fibre s.L ρ))) = Φ v z := by
    obtain ⟨w,rfl⟩ := (places s.L ρ).surjective v
    rw [Equiv.symm_apply_apply]
    exact (congrArg ρ (origin_axis marked w z)).trans (places_apply s.L ρ w (z : Fibre s.L ρ)).symm
  have hi := R.inside
  rw [map_zero] at hi
  let V := @signedOfGaussian s.L (Fibre s.L ρ) (inferInstance : Field s.L)
    (inferInstance : CMType s.L) (inferInstance : Field (Fibre s.L ρ))
    (inferInstance : CMType (Fibre s.L ρ)) _ _ _ _ B.C σ B.isogeny.action _ _
    (B.exponential h σ) (places s.L ρ).symm (s.markedAxes M B) _
    (s.direction_ne M B g σ) (Q.T.weil s.units_for_tate) H k Q.periods ha (Q.graph_trivial R marked pol) (conjugate_inside hi ρ) ⟨G.frame,G.metric⟩
  exact ⟨Q.T,Q.p,Q.norm,Q.minimal,V,Q.division⟩

end Colmez.ChosenBottom.Stage
