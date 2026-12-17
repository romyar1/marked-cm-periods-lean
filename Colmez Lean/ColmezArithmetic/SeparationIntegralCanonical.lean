import ColmezArithmetic.SeparationIntegralModel
import ColmezArithmetic.SeparationIntegralStage
import ColmezArithmetic.SeparationIntegralFrame
import ColmezArithmetic.SeparationIntegralEmbedding

/-!
# A geometric source for the section at a stage or an enlargement

Use the action and the paired exponential of the given eigenchart.
The original line has a normalized Appell–Humbert frame for each
transport. The reading and its nonvanishing are theorems.
-/
noncomputable section
open New New.Space New.Arakelov NumberField SharedLean.CM Real CategoryTheory
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)
    (h : B.Eigenchart)

set_option maxHeartbeats 1200000 in
def CanonicalSection : Prop :=
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  (∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y) ∧
  ∃ (H : IntegralSection B.C.A) (b : (B.L →+* ℂ) → ℝ) (k : H.I)
      (R : @IntegralSection.SignedFrame s.L (inferInstance : Field s.L)
        (inferInstance : CMType s.L) W _ _ _ _ B.C H σ₀ B.isogeny.action _ _
        (B.exponential h σ₀) _ (Equiv.refl _)
        (s.markedAxes M B) _ (s.direction_ne M B g σ₀) k),
    H.bundle.picClass.ParallelogramLaw ∧ H.Adjoint s.L ∧
    MeanControl x B.n (Arch.mean b) B.C.height ∧
    R.coefficient = c σ₀ ∧ R.chart.frameLog = b σ₀ ∧
    ∀ ρ : ℂ ≃+* ℂ, ∃ (T : Tate s.L ρ) (p : BottomFactor a.F),
      T.t = algebraMap a.F s.L p.t ∧ p.Minimal ∧
      let _ := T.weil s.units_for_tate
      let σ := (ρ : ℂ →+* ℂ).comp σ₀
      ∃ R' : @IntegralSection.SignedFrame (Fibre s.L ρ) (inferInstance : Field (Fibre s.L ρ))
          (inferInstance : CMType (Fibre s.L ρ)) (T.weil s.units_for_tate) _ _ _ _ B.C H σ
          B.isogeny.action _ _ (B.exponential h σ) _ (places s.L ρ).symm
          (s.markedAxes M B) _ (s.direction_ne M B g σ) k,
        ‖R'.coefficient‖ = ‖c σ‖ ∧ R'.chart.frameLog = b σ ∧ R.chart.MarkedDivision ρ R'.chart

set_option maxHeartbeats 1800000 in
theorem exponential_of_canonical (hc : s.CanonicalSection M B g σ₀ c h) :
    let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    s.ExponentialSection M B g σ₀ c (B.exponential h) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  obtain ⟨hσ,H,b,k,R,hs,hr,hm,he,hb,hT⟩ := hc
  refine ⟨hσ,B.exponential_datum h,H,b,R.chart,hs,hr,hm,?_,R.onAxes,fun ρ => ?_⟩
  · rw [← he,← hb]
    exact R.reading
  obtain ⟨T,p,ht,hp,R',he',hb',hd⟩ := hT ρ
  let W' := T.weil s.units_for_tate
  refine ⟨T,p,ht,hp,R'.chart,?_,R'.onAxes,hd,k,⟨R.localFrame⟩,⟨R'.localFrame⟩⟩
  exact ⟨R'.coefficient,he',by rw [← hb']; exact R'.reading⟩

theorem level_one_of_canonical (hc : s.CanonicalSection M B g σ₀ c h) :
    s.LevelOneSection M B g σ₀ c := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact s.level_one_of_exponential M B g σ₀ c (B.exponential h)
    (s.exponential_of_canonical M B g σ₀ c h hc)

theorem bottom_of_canonical (hc : s.CanonicalSection M B g σ₀ c h) :
    s.BottomSection M B g σ₀ c :=
  s.bottom_of_level_one M B g σ₀ c (s.level_one_of_canonical M B g σ₀ c h hc)

end Colmez.ChosenBottom.Stage
