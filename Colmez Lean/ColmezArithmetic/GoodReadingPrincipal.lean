import ColmezArithmetic.GoodReadingModelRay
import ColmezArithmetic.SeparationRefineStage

/-!
# The formal point along the marked axes of the principal theta frame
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

open Local.FrameReading HodgeChart MvPowerSeries
attribute [local instance] Colmez.ChosenBottom.Stage.rayPrime
variable [IsGalois ℚ K] (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])

/-- The direction prescribed by the Hodge gauges in each marked coordinate. -/
def input (v : I → ℂ) : TorusSpace s.L :=
  scaled e.symm (s.direction M B g σ₀ ∘ e) v

omit W [Fintype I] [IsGalois ℚ K] [DecidableEq I] in
theorem input_zero : input (M := M) (B := B) (g := g) (σ₀ := σ₀) e 0 = 0 :=
  scaled_zero _ _

set_option maxHeartbeats 750000 in
omit W [IsGalois ℚ K] [DecidableEq I] in
theorem input_linear (v : I → ℂ) :
    Axis.linear (Equiv.refl _) (s.markedAxes M B) (B.C.regular σ₀)
      (s.direction_ne M B g σ₀) (input (M := M) (B := B) (g := g) (σ₀ := σ₀) e v) =
    s.complexDirections M B e (Matrix.diagonal (B.C.t σ₀)) v := by
  funext k
  obtain ⟨i,rfl⟩ := (s.schemeAxes M B e).surjective k
  rw [Axis.linear_apply,complexDirections,LinearMap.comp_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_diagonal]
  change B.C.t σ₀ _ / s.direction M B g σ₀ ((s.markedAxes M B).symm (s.markedAxes M B (e i))) *
      (s.direction M B g σ₀ (e (e.symm ((s.markedAxes M B).symm (s.markedAxes M B (e i))))) *
        v (e.symm ((s.markedAxes M B).symm (s.markedAxes M B (e i))))) =
    B.C.t σ₀ _ * v ((s.schemeAxes M B e).symm (s.schemeAxes M B e i))
  simp only [Equiv.symm_apply_apply]
  field_simp [s.direction_ne M B g σ₀]

set_option maxHeartbeats 850000 in
omit [IsGalois ℚ K] in
theorem taylor_point (hξ : complexPlace p ι ξ = σ₀) (v : I → ℂ) :
    IsTaylorArc (fun z : ℂ => P.point (input (M := M) (B := B) (g := g) (σ₀ := σ₀) e (z • v)))
      (specMap (rayMap v) ≫ s.modelPoint M B p ι e ξ) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have hs := s.model_taylor M B p ι e ξ σ₀ hξ (B.exponential h σ₀).u
    (B.exponential_datum h σ₀) v
  have he (z : ℂ) :
      P.point (input (M := M) (B := B) (g := g) (σ₀ := σ₀) e (z • v)) =
        ((B.exponential h σ₀).u (z • s.complexDirections M B e (Matrix.diagonal (B.C.t σ₀)) v)).left := by
    change ((B.exponential h σ₀).u (Axis.linear (Equiv.refl _) (s.markedAxes M B)
      (B.C.regular σ₀) (s.direction_ne M B g σ₀)
        (input (M := M) (B := B) (g := g) (σ₀ := σ₀) e (z • v)))).left = _
    rw [input_linear,map_smul]
  simp only [he]
  exact hs

end Colmez.ChosenBottom.Stage.PrincipalFrames
