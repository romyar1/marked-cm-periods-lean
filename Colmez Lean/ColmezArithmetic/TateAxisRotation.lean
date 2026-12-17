import ColmezArithmetic.TatePhaseFormula
import ColmezArithmetic.SeparationWeilMarked

/-!
# The rotated tangent coordinates read the rescaled rational points

All formulas are on the diagonal coordinates of the actual exponential.
At the original embedding the axis map is unchanged.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.Axis
variable {F : Type} [Field F] [CMType F] {I : Type} {n : ℕ}
    (e : InfinitePlace F ≃ I) (i : I ≃ Fin n)
    {t : Fin n → ℂ} {s s' : I → ℂ} (ht : ∀ k, t k ≠ 0)
    (hs : ∀ j, s j ≠ 0) (hs' : ∀ j, s' j ≠ 0)

theorem rational_rotation (V W : WeilData F) {q : F} (hq : q ≠ 0)
    (hj : V.j * (q * star q) = W.j)
    (h : ∀ v, s' (e v) = s (e v) / ((‖Φ v q‖ : ℂ) / Φ v q)) (u : Unit → F) :
    linear e i ht hs' (rationalImage V u) = linear e i ht hs (rationalImage W (q⁻¹ • u)) := by
  funext k
  obtain ⟨w,rfl⟩ := i.surjective k
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [linear_apply,linear_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,h,
    rationalImage_rescale,phase_formula V W hq hj]
  rw [div_div_eq_mul_div]
  ring

end Colmez.Vacuum.Axis

namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (q : (B.L →+* ℂ) → s.L) (hq : ∀ σ, q σ ≠ 0)

theorem direction_origin (h₀ : q σ₀ = 1) :
    s.direction M B (g.rotated q hq) σ₀ = s.direction M B g σ₀ := by
  funext v
  exact congrFun (g.rotated_origin q hq h₀) _

theorem direction_rotation (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (ρ : ℂ ≃+* ℂ) :
    let σ := ρ.toRingHom.comp σ₀
    ∀ v : InfinitePlace (Fibre s.L ρ),
      s.direction M B (g.rotated q hq) σ ((places s.L ρ).symm v) =
        s.direction M B g σ ((places s.L ρ).symm v) /
          ((‖Φ v (q σ)‖ : ℂ) / Φ v (q σ)) := by
  intro σ v
  obtain ⟨w,rfl⟩ := (places s.L ρ).surjective v
  rw [Equiv.symm_apply_apply]
  have he : σ (B.φ (B.τ (s.index M B w) (q σ))) = Φ (places s.L ρ w) (q σ) := by
    rw [places_apply]
    exact congrArg ρ ((marked _).trans (AlgHom.congr_fun (s.index_spec M B w) _))
  simp only [direction,CMModel.Fock.rotated,he]

end Colmez.ChosenBottom.Stage
