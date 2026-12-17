import ColmezArithmetic.SeparationIntegralPrincipal

/-!
# The signed frames give rank one before any height estimate

The comparison of the two charts is pointwise in the conjugation.
Apply the doubled theta coordinates and the local expansion comparison
directly. The transported minimal factors belong to the fixed finite
set independently of any statement about their archimedean means.
-/
noncomputable section
open New New.Space New.Arakelov NumberField SharedLean.CM CategoryTheory
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} {s : a.Stage x}
    {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {h : B.Eigenchart} {σ₀ : B.L →+* ℂ}
    (P : s.PrincipalFrames M B g σ₀ h)

set_option maxHeartbeats 2600000 in
theorem analytic_transport (ρ : ℂ ≃+* ℂ) :
    letI := B.isogeny.action
    letI := (P.transport ρ).T.weil s.units_for_tate
    P.R.chart.AnalyticLaw B.C ρ (P.transport ρ).frame.chart (s.index M B)
      (s.direction M B g σ₀) (s.direction M B g ((ρ : ℂ →+* ℂ).comp σ₀)) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let Q := P.transport ρ
  let _ := Q.T.weil s.units_for_tate
  let σ := (ρ : ℂ →+* ℂ).comp σ₀
  have pol := polarized_integral (B := B.C) (ofBasis P.line P.basis) σ₀ (E := s.L) P.polarized
  have ha (v : InfinitePlace s.L) (z : 𝓞 s.L) :
      σ₀ (B.φ (B.τ (s.index M B v) (z : s.L))) = Φ v z :=
    (P.marked _).trans (AlgHom.congr_fun (s.index_spec M B v) (z : s.L))
  let U := B.exponential h
  refine P.R.chart.analytic_of_integral B.C ρ Q.frame.chart (s.index M B) _ _ pol.1 pol.2
    ⟨(U σ₀).u,_,B.exponential_datum h σ₀,P.R.onAxes⟩
    ⟨(U σ).u,_,B.exponential_datum h σ,Q.frame.onAxes⟩
    Q.division P.k P.R.localFrame Q.frame.localFrame
    (P.R.chart.covers_of_axes (U σ₀) _ _ _ (s.direction_ne M B g σ₀) P.R.onAxes)
    (Q.frame.chart.covers_of_axes (U σ) _ _ _ (s.direction_ne M B g σ) Q.frame.onAxes)
    (P.R.chart.equivariant_of_axes (U σ₀) _ _ _ (s.direction_ne M B g σ₀) P.R.onAxes ha)
    (Q.frame.chart.equivariant_of_axes (U σ) _ _ _ (s.direction_ne M B g σ) Q.frame.onAxes ?_)
  intro v z
  obtain ⟨w,rfl⟩ := (places s.L ρ).surjective v
  rw [Equiv.symm_apply_apply]
  exact (congrArg ρ (ha w z)).trans (places_apply s.L ρ w (z : Fibre s.L ρ)).symm

set_option maxHeartbeats 1900000 in
theorem rational_transport (ρ : ℂ ≃+* ℂ) :
    letI := B.isogeny.action
    letI := (P.transport ρ).T.weil s.units_for_tate
    P.R.chart.RationalTransport ρ (P.transport ρ).frame.chart
      (s.direction M B g σ₀) (s.direction M B g ((ρ : ℂ →+* ℂ).comp σ₀)) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let Q := P.transport ρ
  let _ := Q.T.weil s.units_for_tate
  let X := P.R.chart
  let Y := Q.frame.chart
  have h₀ := X.theta_of_analytic B.C ρ Y (s.index M B) _ _ (P.analytic_transport ρ)
    P.R.signed Q.frame.signed
  have h₁ := X.level_one_of_theta B.C ρ Y (s.index M B) _ _ h₀
  have h₂ := X.framed_of_level_one B.C ρ Y (s.index M B) _ _ h₁
  have h₃ := X.polarized_of_framed B.C ρ Y (s.index M B) _ _ h₂
  have h₄ := X.tower_of_polarized B.C ρ Y (s.index M B) _ _ h₃
  have h₅ := X.geometric_of_tower B.C ρ Y (s.index M B) _ _ h₄
  have h₆ := X.single_of_geometric ρ Y _ _ h₅
  have h₇ := X.algebraic_of_single ρ Y _ _ h₆
  have h₈ := X.division_of_algebraic ρ Y _ _ h₇
  exact X.rational_of_division ρ Y _ _ h₈

set_option maxHeartbeats 2000000 in
theorem rankOne {U : Finset a.F} (hU : ∀ p : BottomFactor a.F, p.Minimal → (p.t : a.F) ∈ U)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) :
    s.RankOne M B g σ₀ P.coefficient U := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  refine ⟨hj,P.coefficient_ne,fun ρ => ?_⟩
  let Q := P.transport ρ
  let _ := Q.T.weil s.units_for_tate
  refine ⟨Q.T,⟨Q.p.t,hU Q.p Q.minimal,Q.norm⟩,Q.value,P.coefficient_at ρ,
    Q.T.germ_of_rational s.units_for_tate ?_⟩
  intro N hN u hu
  obtain ⟨u',hu',he⟩ := P.rational_transport ρ N hN u hu
  refine ⟨u',hu',fun v => ?_⟩
  have hi := he v
  rw [P.R.chart.taylor_eq P.R.reading,Q.frame.chart.taylor_eq Q.frame.reading] at hi
  rw [P.origin]
  exact hi

end Colmez.ChosenBottom.Stage.PrincipalFrames
