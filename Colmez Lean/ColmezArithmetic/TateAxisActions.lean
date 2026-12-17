import ColmezArithmetic.TateStagePoints
import ColmezArithmetic.SeparationWeilMarked

/-!
# Integral CM action in the marked and conjugate charts
-/
noncomputable section
open New New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)

include marked in
set_option maxHeartbeats 1300000 in
theorem first_action :
    letI : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    ∀ (b : 𝓞 s.L) z, s.firstPoint M B g σ₀ h (diagonal b z) =
      b • s.firstPoint M B g σ₀ h z := by
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  intro b z
  let U := B.exponential h σ₀
  let p := Axis.linear (Equiv.refl _) (s.markedAxes M B) (B.C.regular σ₀)
    (s.direction_ne M B g σ₀)
  change U.u (p (diagonal b z)) = b • U.u (p z)
  unfold p
  rw [Axis.linear_action (Equiv.refl _) (s.markedAxes M B) (B.C.regular σ₀)
    (s.direction_ne M B g σ₀) (fun i => B.φ.comp (B.τ i)) σ₀ (origin_axis marked)]
  exact U.action b (p z)

include marked in
set_option maxHeartbeats 1500000 in
theorem other_action :
    letI : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    ∀ (ρ : ℂ ≃+* ℂ) (b : 𝓞 (Fibre s.L ρ)) z,
      s.otherPoint M B g σ₀ h ρ (diagonal b z) =
        (show 𝓞 s.L from b) • s.otherPoint M B g σ₀ h ρ z := by
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  intro ρ b z
  let σ := ρ.toRingHom.comp σ₀
  have ha (v : InfinitePlace (Fibre s.L ρ)) (u : 𝓞 (Fibre s.L ρ)) :
      σ (B.φ (B.τ (s.markedAxes M B ((places s.L ρ).symm v)) (u : Fibre s.L ρ))) = Φ v u := by
    obtain ⟨w,rfl⟩ := (places s.L ρ).surjective v
    rw [Equiv.symm_apply_apply]
    exact (congrArg ρ (origin_axis marked w u)).trans (places_apply s.L ρ w (u : Fibre s.L ρ)).symm
  let U := B.exponential h σ
  let p := Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular σ)
    (s.direction_ne M B g σ)
  change U.u (p (diagonal b z)) = (show 𝓞 s.L from b) • U.u (p z)
  unfold p
  rw [Axis.linear_action (F := Fibre s.L ρ) (places s.L ρ).symm (s.markedAxes M B)
    (B.C.regular σ) (s.direction_ne M B g σ) (fun i => B.φ.comp (B.τ i)) σ ha]
  exact U.action b (p z)

end Colmez.ChosenBottom.Stage
