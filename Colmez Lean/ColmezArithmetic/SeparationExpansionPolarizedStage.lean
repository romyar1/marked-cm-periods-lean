import ColmezArithmetic.SeparationExpansionPolarized
import ColmezArithmetic.SeparationExpansionTowerStage
import ColmezArithmetic.SeparationTateStage

/-!
# The bottom section from a polarized family

The polarized line and CM action are specified at each level.
Field transitions and extensions of the two valuations suffice
for every comparison of levels.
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
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)

def PolarizedSection : Prop :=
  ∃ (H : IntegralSection B.C.A) (b : (B.L →+* ℂ) → ℝ) (C₀ : H.Chart σ₀ s.L),
    MeanControl x B.n (Arch.mean b) B.C.height ∧
    C₀.Reading (c σ₀) (b σ₀) ∧
    ∀ ρ : ℂ ≃+* ℂ, ∃ (T : Tate s.L ρ) (p : BottomFactor a.F),
      T.t = algebraMap a.F s.L p.t ∧ p.Minimal ∧
      let _ := T.weil s.units_for_tate
      let σ := (ρ : ℂ →+* ℂ).comp σ₀
      ∃ C : H.Chart σ (Fibre s.L ρ), C.MetricReading (c σ) (b σ) ∧
        C₀.PolarizedLaw B.C ρ C (s.index M B) (s.direction M B g σ₀) (s.direction M B g σ)

theorem tower_of_polarized (h : s.PolarizedSection M B g σ₀ c) :
    s.TowerSection M B g σ₀ c := by
  obtain ⟨H,b,C₀,hd,h₀,hT⟩ := h
  refine ⟨H,b,C₀,hd,h₀,fun ρ => ?_⟩
  obtain ⟨T,p,ht,hp,C,hc,hg⟩ := hT ρ
  let W' := T.weil s.units_for_tate
  exact ⟨T,p,ht,hp,C,hc,C₀.tower_of_polarized B.C ρ C (s.index M B) _ _ hg⟩

theorem bottom_of_polarized (h : s.PolarizedSection M B g σ₀ c) :
    s.BottomSection M B g σ₀ c :=
  s.bottom_of_tower M B g σ₀ c (s.tower_of_polarized M B g σ₀ c h)

end Colmez.ChosenBottom.Stage
