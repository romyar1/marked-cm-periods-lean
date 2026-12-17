import ColmezArithmetic.SeparationVacuumGeometric

/-!
# From a pullback of power models to rank-one transport

The remaining comparison data are ordinary algebraic section
expansions, one geometric similitude square, and the Tate
identification of division points on the two fibres.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ) (D : Finset a.F)

def GeometricSection : Prop :=
  ∃ (H : IntegralSection B.C.A) (b : (B.L →+* ℂ) → ℝ) (C₀ : H.Chart σ₀ s.L),
    MeanControl x B.n (Arch.mean b) B.C.height ∧
    C₀.Reading (c σ₀) (b σ₀) ∧
    ∀ ρ : ℂ ≃+* ℂ, ∃ T : Tate s.L ρ, (∃ t ∈ D, T.t = algebraMap a.F s.L t) ∧
      let _ := T.weil s.units_for_tate
      let σ := (ρ : ℂ →+* ℂ).comp σ₀
      ∃ C : H.Chart σ (Fibre s.L ρ), C.MetricReading (c σ) (b σ) ∧
        C₀.GeometricLaw ρ C (s.direction M B g σ₀) (s.direction M B g σ)

variable (h : s.GeometricSection M B g σ₀ c D)
include h

theorem single_of_geometric : s.SingleSection M B g σ₀ c D := by
  obtain ⟨H,b,C₀,hd,h₀,hT⟩ := h
  refine ⟨H,b,C₀,hd,h₀,fun ρ => ?_⟩
  obtain ⟨T,ht,C,hc,hg⟩ := hT ρ
  let W' := T.weil s.units_for_tate
  exact ⟨T,ht,C,hc,C₀.single_of_geometric ρ C _ _ hg⟩

theorem primitive_of_geometric : s.PrimitiveSection M B g σ₀ c D :=
  s.primitive_of_single M B g σ₀ c D (s.single_of_geometric M B g σ₀ c D h)

theorem rankOne_of_geometric (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) :
    s.RankOne M B g σ₀ c D ∧ s.ControlledMean M B (fun σ => log ‖c σ‖) :=
  s.primitive_section M B g σ₀ c D (s.primitive_of_geometric M B g σ₀ c D h) hj

end Colmez.ChosenBottom.Stage
