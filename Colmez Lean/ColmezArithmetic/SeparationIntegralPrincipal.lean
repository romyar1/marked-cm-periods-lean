import ColmezArithmetic.SeparationIntegralCanonical
import ColmezArithmetic.SeparationPhaseAxes
import ColmezArithmetic.SeparationIntegralPolarization

/-!
# Principalized lines on the given model

The only polarization check is over the distinguished complex fibre.
One frame gives the marked coefficient. Its transported frames give
the same norm at equal embeddings by uniqueness of the normalized
frame and invariance of Haar probability. The vacuum phases can vary
with the transport.
-/
noncomputable section
open New New.Space New.Arakelov NumberField SharedLean.CM Real CategoryTheory
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

abbrev OriginFrame (H : IntegralSection B.C.A) (k : H.I) :=
  @IntegralSection.SignedFrame s.L (inferInstance : Field s.L)
    (inferInstance : CMType s.L) W _ _ _ _ B.C H σ₀ B.isogeny.action _ _
    (B.exponential h σ₀) _ (Equiv.refl _) (s.markedAxes M B) _ (s.direction_ne M B g σ₀) k

abbrev TransportedFrame (H : IntegralSection B.C.A) (k : H.I) (ρ : ℂ ≃+* ℂ) (T : Tate s.L ρ) :=
  let σ := (ρ : ℂ →+* ℂ).comp σ₀
  @IntegralSection.SignedFrame (Fibre s.L ρ) (inferInstance : Field (Fibre s.L ρ))
    (inferInstance : CMType (Fibre s.L ρ)) (T.weil s.units_for_tate) _ _ _ _ B.C H σ
    B.isogeny.action _ _ (B.exponential h σ) _ (places s.L ρ).symm
    (s.markedAxes M B) _ (s.direction_ne M B g σ) k

structure LineTransport {H : IntegralSection B.C.A} {k : H.I}
    (R : s.OriginFrame M B g σ₀ h H k) (ρ : ℂ ≃+* ℂ) where
  T : Tate s.L ρ
  p : BottomFactor a.F
  norm : T.t = algebraMap a.F s.L p.t
  minimal : p.Minimal
  frame : s.TransportedFrame M B g σ₀ h H k ρ T
  division : let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
             let _ := T.weil s.units_for_tate
             R.chart.MarkedDivision ρ frame.chart


section
variable {s M B g σ₀ h} {H : IntegralSection B.C.A} {k : H.I} {ρ : ℂ ≃+* ℂ}
    {R : s.OriginFrame M B g σ₀ h H k} (Q : s.LineTransport M B g σ₀ h R ρ)

def OriginFrame.value (V : s.OriginFrame M B g σ₀ h H k) : ℂ := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact V.coefficient

def LineTransport.value : ℂ := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  exact Q.frame.coefficient

def LineTransport.normLog : ℝ := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  exact Q.frame.chart.frameLog

theorem LineTransport.value_ne : Q.value ≠ 0 := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  exact Q.frame.coefficient_ne

theorem LineTransport.normLog_eq (hb : H.S = H.basis ()) : Q.normLog = log ‖Q.value‖ := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  exact Q.frame.frameLog_of_basis hb

omit W in
private theorem same_point (u v : B.L →+* ℂ) (he : u = v) (w : Fin B.n → ℂ) :
    let _ := B.isogeny.action
    ((B.exponential h u).u w).left = ((B.exponential h v).u w).left := by
  subst v
  rfl

set_option maxHeartbeats 1600000 in
theorem LineTransport.norm_eq {τ : ℂ ≃+* ℂ} (Q' : s.LineTransport M B g σ₀ h R τ)
    (he : (ρ : ℂ →+* ℂ).comp σ₀ = (τ : ℂ →+* ℂ).comp σ₀) :
    ‖Q.value‖ = ‖Q'.value‖ := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  let _ := Q'.T.weil s.units_for_tate
  let σ := (ρ : ℂ →+* ℂ).comp σ₀
  let σ' := (τ : ℂ →+* ℂ).comp σ₀
  have hc := Q.frame.chart.covers_of_linear (B.exponential h σ)
    (Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular σ)
      (s.direction_ne M B g σ)) (fun _ => rfl)
  refine Chart.Local.norm_eq_of_axes (places s.L ρ).symm (places s.L τ).symm
    Q.frame.localFrame Q'.frame.localFrame hc Q'.frame.signed Q.frame.automorphy
    Q'.frame.automorphy ?_ Q.frame.evaluates Q'.frame.evaluates
  intro z
  have hz := permute_axes (places s.L ρ).symm (places s.L τ).symm (s.markedAxes M B)
    (B.C.regular σ) (B.C.regular σ') (s.direction_ne M B g σ) (s.direction_ne M B g σ')
    (congrArg B.C.t he) (congrArg (s.direction M B g) he) z
  change ((B.exponential h σ').u (Axis.linear _ _ _ _ _)).left =
    ((B.exponential h σ).u (Axis.linear _ _ _ _ _)).left
  rw [hz]
  let w := Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular σ)
    (s.direction_ne M B g σ) z
  exact same_point (h := h) _ _ he.symm w

set_option maxHeartbeats 1600000 in
theorem LineTransport.norm_origin (he : (ρ : ℂ →+* ℂ).comp σ₀ = σ₀) :
    ‖Q.value‖ = ‖R.value‖ := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  let σ := (ρ : ℂ →+* ℂ).comp σ₀
  have hc := Q.frame.chart.covers_of_linear (B.exponential h σ)
    (Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular σ)
      (s.direction_ne M B g σ)) (fun _ => rfl)
  refine Chart.Local.norm_eq_of_axes (places s.L ρ).symm (Equiv.refl (InfinitePlace s.L))
    Q.frame.localFrame R.localFrame hc R.signed Q.frame.automorphy R.automorphy ?_
    Q.frame.evaluates R.evaluates
  intro z
  have hz := permute_axes (places s.L ρ).symm (Equiv.refl (InfinitePlace s.L)) (s.markedAxes M B)
    (B.C.regular σ) (B.C.regular σ₀) (s.direction_ne M B g σ) (s.direction_ne M B g σ₀)
    (congrArg B.C.t he) (congrArg (s.direction M B g) he) z
  change ((B.exponential h σ₀).u (Axis.linear _ _ _ _ _)).left =
    ((B.exponential h σ).u (Axis.linear _ _ _ _ _)).left
  rw [hz]
  let w := Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular σ)
    (s.direction_ne M B g σ) z
  exact same_point (h := h) _ _ he.symm w

end

set_option maxHeartbeats 1200000 in
structure PrincipalFrames where
  marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y
  I : Type
  line : LineBundle B.C.A.left I
  basis : Module.Basis Unit (𝓞 B.L) (line.H0 (𝓞 B.L))
  polarized : let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
              (ofBasis line basis).Polarized (B := B.C) σ₀ s.L
  k : I
  R : s.OriginFrame M B g σ₀ h (ofBasis line basis) k
  transport : ∀ ρ, s.LineTransport M B g σ₀ h R ρ

namespace PrincipalFrames
variable {s M B g σ₀ h} (P : s.PrincipalFrames M B g σ₀ h)

/-- The exact degree formula is an additional assertion on a marked
frame. The frame, its normalized coefficient and its transports are
defined independently of this height identity. -/
def Degree : Prop :=
  -Arch.mean (fun σ => (P.transport (liftEmbedding σ₀ σ)).normLog) =
    -(B.C.height / 2 + B.n / 4 * log (2 * π))

def coefficient (σ : B.L →+* ℂ) :=
  if σ = σ₀ then P.R.value else (P.transport (liftEmbedding σ₀ σ)).value

theorem coefficient_at (ρ : ℂ ≃+* ℂ) :
    ‖(P.transport ρ).value‖ = ‖P.coefficient ((ρ : ℂ →+* ℂ).comp σ₀)‖ := by
  unfold coefficient
  split
  · exact (P.transport ρ).norm_origin ‹_›
  · exact (P.transport ρ).norm_eq _ (lift_comp _ _).symm

theorem origin : P.coefficient σ₀ = P.R.value := by simp [coefficient]

theorem coefficient_ne (σ : B.L →+* ℂ) : P.coefficient σ ≠ 0 := by
  rw [← norm_ne_zero_iff,← lift_comp σ₀ σ,← P.coefficient_at]
  exact norm_ne_zero_iff.mpr (P.transport _).value_ne

def basisNorm (σ : B.L →+* ℂ) := (P.transport (liftEmbedding σ₀ σ)).normLog

def Control : Prop := MeanControl x B.n (Arch.mean P.basisNorm) B.C.height

theorem control_of_degree (hd : P.Degree) : P.Control := Or.inl hd

theorem control_of_bound
    (hb : |Arch.mean P.basisNorm| ≤ B.n * (x : ℝ)^30) : P.Control := Or.inr hb

theorem basisNorm_eq (σ : B.L →+* ℂ) : P.basisNorm σ = log ‖P.coefficient σ‖ := by
  have he := P.coefficient_at (liftEmbedding σ₀ σ)
  rw [lift_comp] at he
  exact ((P.transport _).normLog_eq rfl).trans (congrArg log he)

set_option maxHeartbeats 1800000 in
theorem canonical (hd : P.Control) : s.CanonicalSection M B g σ₀ P.coefficient h := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have pol := polarized_integral (B := B.C) (ofBasis P.line P.basis) σ₀ (E := s.L) P.polarized
  refine ⟨P.marked,ofBasis P.line P.basis,P.basisNorm,P.k,P.R,pol.1,pol.2,hd,
    P.origin.symm,?_,fun ρ => ?_⟩
  · rw [P.basisNorm_eq,P.origin]
    exact P.R.frameLog_of_basis rfl
  let Q := P.transport ρ
  refine ⟨Q.T,Q.p,Q.norm,Q.minimal,Q.frame,P.coefficient_at ρ,?_,Q.division⟩
  rw [P.basisNorm_eq,← P.coefficient_at]
  exact Q.normLog_eq rfl

theorem level_one (hd : P.Control) : s.LevelOneSection M B g σ₀ P.coefficient :=
  s.level_one_of_canonical M B g σ₀ _ h (P.canonical hd)

theorem bottom (hd : P.Control) : s.BottomSection M B g σ₀ P.coefficient :=
  s.bottom_of_canonical M B g σ₀ _ h (P.canonical hd)

end PrincipalFrames
end Colmez.ChosenBottom.Stage
