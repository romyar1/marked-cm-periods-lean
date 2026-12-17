import ColmezArithmetic.SeparationWeilConstruct

/-!
# Canonical transport of the original signed frame

The stage only has to provide the Tate marking, including the period
lattice and the action on one division generator per level. A metric,
frame and coefficient in the target fibre are then constructed.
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
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {h : B.Eigenchart}
    {H : IntegralSection B.C.A} {k : H.I} {ρ : ℂ ≃+* ℂ}
    (Q : s.TateMarking M B g σ₀ h ρ) (R : s.OriginFrame M B g σ₀ h H k)

set_option maxHeartbeats 2200000 in
def TateMarking.canonicalTransport (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (pol : let _ := B.isogeny.action
           H.Polarized (B := B.C) σ₀ s.L) :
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
  have hp := polarized_integral (B := B.C) H σ₀ (E := s.L) pol
  have hc := R.chart.covers_of_axes (B.exponential h σ₀) _ _ _ (s.direction_ne M B g σ₀) R.onAxes
  have act := R.chart.equivariant_of_axes (B.exponential h σ₀) _ _ _
    (s.direction_ne M B g σ₀) R.onAxes (origin_axis marked)
  let V := conjugateFrame (s.markedAxes M B) (s.direction_ne M B g σ) R.chart ρ R.F
    (B.exponential h σ) (places s.L ρ).symm k hc act Q.periods ha hp.1 R.automorphy
    Q.T.pairing Q.division (Q.graph_trivial R marked pol) hi
  exact ⟨Q.T,Q.p,Q.norm,Q.minimal,V,Q.division⟩
end Colmez.ChosenBottom.Stage
