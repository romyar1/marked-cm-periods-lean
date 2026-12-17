import ColmezArithmetic.TateProjective
import ColmezArithmetic.TateAxisActions
import ColmezArithmetic.TateStageRotation

/-!
# Deriving the division marking from projective charts

The skew element is defined over the bottom field. The projective
endomorphisms constructed for its stabilizer therefore apply to the
entire relative Galois group of the cyclotomic stage.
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

theorem fixes_skew (γ : Gal(s.L/a.F)) : γ s.weil.some.data.j = s.weil.some.data.j := by
  have eq : s.weil.some.data.j = -1 / algebraMap a.F s.L (a.imaginary : a.F) := s.weil.some.j_eq
  rw [eq,map_div₀,map_neg,map_one,γ.commutes]

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 2400000 in
theorem division_of_projective
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (hX : CMExponential.Projective (Refinement.fibre σ₀ B.C.A))
    (origin : letI := s.weil.some.data
              SignedAxes (ofParallelogram B.C.A N r hr law) σ₀ s.L (s.firstPoint M B g σ₀ h))
    (j' : (B.L →+* ℂ) → s.L) (hj : j' σ₀ = s.weil.some.data.j)
    (charts : ∀ ρ : ℂ ≃+* ℂ, ∃ V : WeilData (Fibre s.L ρ),
      (show s.L from V.j) = j' (ρ.toRingHom.comp σ₀) ∧
      letI := V
      SignedAxes (ofParallelogram B.C.A N r hr law) (ρ.toRingHom.comp σ₀) (Fibre s.L ρ)
        (s.otherPoint M B g σ₀ h ρ)) :
    letI := s.weil.some.data
    ∃ g' : B.Fock, s.direction M B g' σ₀ = s.direction M B g σ₀ ∧
      Nonempty (∀ ρ, s.DivisionMarking M B g' σ₀ h ρ) := by
  let := s.weil.some.data
  let := a.t
  have : IsGalois a.F s.L := IsCyclotomicExtension.isGalois {Scales.q a.Q x} a.F s.L
  let Y := ofParallelogram B.C.A N r hr law
  let : ModuleObj (𝓞 s.L) Y.group := B.isogeny.action
  have H := projective_normalization (M := Y) (η := σ₀) (f := s.firstPoint M B g σ₀ h)
    (f' := s.otherPoint M B g σ₀ h) s.weil.some a.data s.units_for_tate s.fixes_skew law hX
    (s.first_action M B g σ₀ h marked) (s.other_action M B g σ₀ h marked)
    origin j' hj charts
  obtain ⟨q,hq,ho,hq'⟩ := H
  refine ⟨g.rotated q hq,s.direction_origin M B g σ₀ q hq ho,⟨fun ρ => Classical.choice ?_⟩⟩
  obtain ⟨D,T,p,hn,hm,hj',he⟩ := hq' ρ
  exact s.rotated_division M B g σ₀ h q hq ho marked ρ D T p hn hm hj' he

end Colmez.ChosenBottom.Stage
