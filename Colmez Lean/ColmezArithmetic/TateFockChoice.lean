import ColmezArithmetic.TateStageRotation
import ColmezArithmetic.TateLocalChart

/-!
# Reassembling the prescribed directions on the arithmetic eigenchart

Norm-preserving changes give a single Fock system with the same
integral units. The original point map and the finite polarization
only use the distinguished directions.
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

theorem fock_choice (u : (B.L →+* ℂ) → InfinitePlace s.L → ℂ)
    (norm : ∀ σ v, ‖u σ v‖ = ‖s.direction M B g σ v‖) :
    ∃ g' : B.Fock, ∀ σ, s.direction M B g' σ = u σ := by
  let e := s.markedAxes M B
  let g' : B.Fock := {
    unit := g.unit
    z := fun σ i => u σ (e.symm i)
    pairing := by
      intro σ i
      have hn : ‖u σ (e.symm i)‖ = ‖g.z σ (e (e.symm i))‖ := norm σ _
      rw [hn,e.apply_symm_apply,g.pairing] }
  refine ⟨g',fun σ => ?_⟩
  funext v
  change u σ (e.symm (e v)) = u σ v
  rw [e.symm_apply_apply]

variable {g' : B.Fock}

set_option maxHeartbeats 1200000 in
theorem firstPoint_congr (he : s.direction M B g' σ₀ = s.direction M B g σ₀) :
    s.firstPoint M B g' σ₀ h = s.firstPoint M B g σ₀ h := by
  let := B.isogeny.action
  apply AddMonoidHom.ext
  intro z
  change (B.exponential h σ₀).u (Axis.linear (Equiv.refl _) (s.markedAxes M B)
      (B.C.regular σ₀) (s.direction_ne M B g' σ₀) z) =
    (B.exponential h σ₀).u (Axis.linear (Equiv.refl _) (s.markedAxes M B)
      (B.C.regular σ₀) (s.direction_ne M B g σ₀) z)
  apply congrArg (B.exponential h σ₀).u
  funext i
  rw [Axis.linear_apply,Axis.linear_apply,he]

variable [W : WeilData s.L]

set_option maxHeartbeats 1300000 in
theorem finite_congr {k : J} (Q : s.FinitePolarization M B g σ₀ h N k)
    (he : s.direction M B g' σ₀ = s.direction M B g σ₀) :
    s.FinitePolarization M B g' σ₀ h N k :=
  letI : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  Poincare.FiniteMarking.congr_direction Q he

end Colmez.ChosenBottom.Stage
