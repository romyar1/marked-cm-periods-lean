import ColmezArithmetic.TateChooseCharts
import ColmezArithmetic.TateFockChoice
import ColmezArithmetic.TateStageProjective

/-!
# The marked charts at one lift per embedding suffice

Directions are chosen before the bottom-field normalization. Both
choices fix the original embedding, including its finite pairing tests.
-/
noncomputable section
open New New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)
    {J : Type} {N : LineBundle B.C.A.left J} {r : J → PointFn (Spec (of (𝓞 B.L)))}
    (hr : (N.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 B.L)))) ⟶ B.C.A).left).IsFrame r)
    (law : N.picClass.ParallelogramLaw)

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2600000 in
theorem division_of_chart_family
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (hX : CMExponential.Projective (Refinement.fibre σ₀ B.C.A))
    (origin : letI := s.weil.some.data
              SignedAxes (ofParallelogram B.C.A N r hr law) σ₀ s.L (s.firstPoint M B g σ₀ h))
    (others : ∀ σ : B.L →+* ℂ, σ ≠ σ₀ → ∃ ρ : ℂ ≃+* ℂ,
      ρ.toRingHom.comp σ₀ = σ ∧ s.ConjugateAt M B g σ₀ h hr law ρ) :
    letI := s.weil.some.data
    ∃ g' : B.Fock, s.direction M B g' σ₀ = s.direction M B g σ₀ ∧
      Nonempty (∀ ρ, s.DivisionMarking M B g' σ₀ h ρ) := by
  let : WeilData s.L := s.weil.some.data
  choose u c hn h₀ hx using s.choose_at_embedding M B g σ₀ h hr law marked origin others
  obtain ⟨g₁,hg⟩ := s.fock_choice M B g u hn
  have h₁ : s.direction M B g₁ σ₀ = s.direction M B g σ₀ :=
    (hg σ₀).trans (h₀ σ₀ rfl).1
  have hfirst : SignedAxes (ofParallelogram B.C.A N r hr law) σ₀ s.L
      (s.firstPoint M B g₁ σ₀ h) := by
    rw [s.firstPoint_congr M B g σ₀ h h₁]
    exact origin
  have hother (ρ : ℂ ≃+* ℂ) : ∃ V : WeilData (Fibre s.L ρ),
      (show s.L from V.j) = c (ρ.toRingHom.comp σ₀) ∧
      letI := V
      SignedAxes (ofParallelogram B.C.A N r hr law) (ρ.toRingHom.comp σ₀) (Fibre s.L ρ)
        (s.otherPoint M B g₁ σ₀ h ρ) := by
    apply s.other_local_chart M B g₁ σ₀ h hr law ρ
    rw [hg]
    exact hx _ ρ rfl
  obtain ⟨g',he,hd⟩ := s.division_of_projective M B g₁ σ₀ h hr law marked hX hfirst c
    (h₀ σ₀ rfl).2 hother
  exact ⟨g',he.trans h₁,hd⟩

end Colmez.ChosenBottom.Stage
