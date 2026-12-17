import ColmezArithmetic.TateLocalChart
import ColmezArithmetic.TateLabels

/-!
# Choosing one chart over each embedding

A lift compares all the CM embeddings because the eigencharacters
split over the field of definition. Over the original embedding use
the given map and the original skew element.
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

variable (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)

include marked in
theorem lifts_match {ρ τ' : ℂ ≃+* ℂ} (e : ρ.toRingHom.comp σ₀ = τ'.toRingHom.comp σ₀) :
    placeEquivOfRingEquiv s.L ρ = placeEquivOfRingEquiv s.L τ' ∧
    (CMType.conjBy (E := s.L) ρ).toPlaceEmbedding =
      (CMType.conjBy (E := s.L) τ').toPlaceEmbedding := by
  apply matching_labels
  intro v y
  have hy : σ₀ (B.φ (B.τ (s.index M B v) y)) = Φ v y :=
    (marked _).trans (AlgHom.congr_fun (s.index_spec M B v) y)
  rw [← hy]
  exact RingHom.congr_fun e _

include marked in
theorem lifts_fix {ρ : ℂ ≃+* ℂ} (e : ρ.toRingHom.comp σ₀ = σ₀) :
    placeEquivOfRingEquiv s.L ρ = Equiv.refl _ ∧
    (CMType.conjBy (E := s.L) ρ).toPlaceEmbedding = (inferInstance : CMType s.L).toPlaceEmbedding := by
  apply fixed_labels
  intro v y
  have hy : σ₀ (B.φ (B.τ (s.index M B v) y)) = Φ v y :=
    (marked _).trans (AlgHom.congr_fun (s.index_spec M B v) y)
  rw [← hy]
  exact RingHom.congr_fun e _

variable [W : WeilData s.L]

include marked in
set_option maxHeartbeats 1800000 in
theorem choose_at_embedding
    (origin : SignedAxes (ofParallelogram B.C.A N r hr law) σ₀ s.L (s.firstPoint M B g σ₀ h))
    (others : ∀ σ : B.L →+* ℂ, σ ≠ σ₀ → ∃ ρ : ℂ ≃+* ℂ,
      ρ.toRingHom.comp σ₀ = σ ∧ s.ConjugateAt M B g σ₀ h hr law ρ)
    (σ : B.L →+* ℂ) :
    ∃ (u : InfinitePlace s.L → ℂ) (c : s.L),
      (∀ v, ‖u v‖ = ‖s.direction M B g σ v‖) ∧
      (σ = σ₀ → u = s.direction M B g σ₀ ∧ c = W.j) ∧
      ∀ ρ : ℂ ≃+* ℂ, ρ.toRingHom.comp σ₀ = σ →
        s.LocalChart M B h hr law σ (CMType.conjBy (E := s.L) ρ).toPlaceEmbedding
          (placeEquivOfRingEquiv s.L ρ) u c := by
  by_cases he : σ = σ₀
  · subst σ
    refine ⟨s.direction M B g σ₀,W.j,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,?_⟩
    intro ρ e
    obtain ⟨hp,hc⟩ := s.lifts_fix M B σ₀ marked e
    rw [hp,hc]
    exact s.first_local_chart M B g σ₀ h hr law origin
  obtain ⟨ρ,e,u,c,hu,H⟩ := others σ he
  rw [e] at hu H
  refine ⟨u,c,hu,fun h' => (he h').elim,?_⟩
  intro τ' e'
  obtain ⟨hp,hc⟩ := s.lifts_match M B σ₀ marked (e'.trans e.symm)
  rw [hp,hc]
  exact H

end Colmez.ChosenBottom.Stage
