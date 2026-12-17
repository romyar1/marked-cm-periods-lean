import ColmezArithmetic.TateStagePoints
import ColmezArithmetic.TateCharts

/-!
# One fibre with freely chosen unitary coordinates

Only the labels, permutation, embedding and tangent coordinates enter
the geometric realization. The lift to a complex automorphism is
irrelevant when these parameters agree.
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

set_option maxHeartbeats 1400000 in
def LocalChart (σ : B.L →+* ℂ) (pe : PlaceEmbedding s.L)
    (e : InfinitePlace s.L ≃ InfinitePlace s.L) (u : InfinitePlace s.L → ℂ) (c : s.L) : Prop :=
  ∃ (hu : ∀ v, u v ≠ 0) (V : WeilData (WithPlaceEmbedding s.L pe)),
    (show s.L from V.j) = c ∧
    letI := V
    SignedAxes (ofParallelogram B.C.A N r hr law) σ (WithPlaceEmbedding s.L pe)
      (@axisMap (WithPlaceEmbedding s.L pe) (inferInstance : Field (WithPlaceEmbedding s.L pe))
        (inferInstance : CMType (WithPlaceEmbedding s.L pe)) _ _ _ _ B.C σ B.isogeny.action _ _
        (B.exponential h σ) _ e.symm (s.markedAxes M B) u hu)

def ConjugateAt (ρ : ℂ ≃+* ℂ) : Prop :=
  let σ := ρ.toRingHom.comp σ₀
  ∃ (u : InfinitePlace s.L → ℂ) (c : s.L),
    (∀ v, ‖u v‖ = ‖s.direction M B g σ v‖) ∧
    s.LocalChart M B h hr law σ (CMType.conjBy (E := s.L) ρ).toPlaceEmbedding
      (placeEquivOfRingEquiv s.L ρ) u c

variable [W : WeilData s.L]

theorem first_local_chart
    (H : SignedAxes (ofParallelogram B.C.A N r hr law) σ₀ s.L (s.firstPoint M B g σ₀ h)) :
    s.LocalChart M B h hr law σ₀ (inferInstance : CMType s.L).toPlaceEmbedding
      (Equiv.refl _) (s.direction M B g σ₀) W.j :=
  ⟨s.direction_ne M B g σ₀,W,rfl,H⟩

omit W in
theorem other_local_chart (ρ : ℂ ≃+* ℂ) (c : s.L)
    (H : s.LocalChart M B h hr law (ρ.toRingHom.comp σ₀)
      (CMType.conjBy (E := s.L) ρ).toPlaceEmbedding (placeEquivOfRingEquiv s.L ρ)
      (s.direction M B g (ρ.toRingHom.comp σ₀)) c) :
    ∃ V : WeilData (Fibre s.L ρ), (show s.L from V.j) = c ∧
      letI := V
      SignedAxes (ofParallelogram B.C.A N r hr law) (ρ.toRingHom.comp σ₀) (Fibre s.L ρ)
        (s.otherPoint M B g σ₀ h ρ) := by
  obtain ⟨_,V,hj,H⟩ := H
  exact ⟨V,hj,H⟩

end Colmez.ChosenBottom.Stage
