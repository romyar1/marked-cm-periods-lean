import ColmezArithmetic.SeparationTateNormalize
import ColmezArithmetic.SeparationVacuumGeometricStage

/-!
# Uniform bottom factors before choosing stages and charts

The input concerns each conjugate of a single stage, in coordinates
minimizing the size of the bottom generator. The same finite set then works for
every such chart, including the charts over enlarged fields.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Real
open scoped Classical
namespace Colmez.ChosenBottom
open Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}

namespace Stage
variable (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)

def BottomSection : Prop :=
  ∃ (H : IntegralSection B.C.A) (b : (B.L →+* ℂ) → ℝ) (C₀ : H.Chart σ₀ s.L),
    MeanControl x B.n (Arch.mean b) B.C.height ∧
    C₀.Reading (c σ₀) (b σ₀) ∧
    ∀ ρ : ℂ ≃+* ℂ, ∃ (T : Tate s.L ρ) (p : BottomFactor a.F),
      T.t = algebraMap a.F s.L p.t ∧ p.Minimal ∧
      let _ := T.weil s.units_for_tate
      let σ := (ρ : ℂ →+* ℂ).comp σ₀
      ∃ C : H.Chart σ (Fibre s.L ρ), C.MetricReading (c σ) (b σ) ∧
        C₀.GeometricLaw ρ C (s.direction M B g σ₀) (s.direction M B g σ)

theorem geometric_of_bottom {U : Finset a.F}
    (hU : ∀ p : BottomFactor a.F, p.Minimal → (p.t : a.F) ∈ U)
    (h : s.BottomSection M B g σ₀ c) : s.GeometricSection M B g σ₀ c U := by
  obtain ⟨H,b,C₀,hd,h₀,hT⟩ := h
  refine ⟨H,b,C₀,hd,h₀,fun ρ => ?_⟩
  obtain ⟨T,p,ht,hp,hg⟩ := hT ρ
  exact ⟨T,⟨p.t,hU p hp,ht⟩,hg⟩

end Stage

def UniformGeometric (a : ChosenBottom S ((ω.comp j).comp τ)) (U : Finset a.F) : Prop :=
  ∀ {x : ℕ} (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [_W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ),
    s.BottomSection M B g σ₀ c → s.GeometricSection M B g σ₀ c U

theorem exists_uniform_geometric (a : ChosenBottom S ((ω.comp j).comp τ)) :
    ∃ U : Finset a.F, UniformGeometric (ω := ω) (j := j) (τ := τ) a U := by
  obtain ⟨U,hU⟩ := BottomFactor.finite_minimal a.F
  refine ⟨U,?_⟩
  intro x s M B g _ σ₀ c
  exact s.geometric_of_bottom M B g σ₀ c hU

end Colmez.ChosenBottom
