import ColmezArithmetic.TateAxisRotation
import ColmezArithmetic.TateHalfRescale

/-!
# Reading the rescaled generators on the stage scheme

The rational coordinates can be tested on the unscaled conjugate
chart. Rotation of the tangent vectors does not change the original
marking or any of the Fock norms.
-/
noncomputable section
open New New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (h : B.Eigenchart) (ρ : ℂ ≃+* ℂ)

def firstPoint :=
  @axisMap s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
    _ _ _ _ B.C σ₀ B.isogeny.action _ _ (B.exponential h σ₀) _ (Equiv.refl _) (s.markedAxes M B) _
    (s.direction_ne M B g σ₀)

def otherPoint :=
  let σ := ρ.toRingHom.comp σ₀
  @axisMap (Fibre s.L ρ) (inferInstance : Field (Fibre s.L ρ))
    (inferInstance : CMType (Fibre s.L ρ)) _ _ _ _ B.C σ B.isogeny.action _ _
    (B.exponential h σ) _ (places s.L ρ).symm (s.markedAxes M B) _
    (s.direction_ne M B g σ)

variable (q : (B.L →+* ℂ) → s.L) (hq : ∀ σ, q σ ≠ 0)

theorem firstPoint_rotated (ho : q σ₀ = 1) :
    s.firstPoint M B (g.rotated q hq) σ₀ h = s.firstPoint M B g σ₀ h := by
  let := B.isogeny.action
  apply AddMonoidHom.ext
  intro z
  change (B.exponential h σ₀).u (Axis.linear (Equiv.refl _) (s.markedAxes M B) (B.C.regular σ₀) (s.direction_ne M B (g.rotated q hq) σ₀) z) =
    (B.exponential h σ₀).u (Axis.linear (Equiv.refl _) (s.markedAxes M B) (B.C.regular σ₀) (s.direction_ne M B g σ₀) z)
  apply congrArg (B.exponential h σ₀).u
  funext i
  rw [Axis.linear_apply,Axis.linear_apply,s.direction_origin M B g σ₀ q hq ho]

set_option maxHeartbeats 1600000 in
theorem otherPoint_rotated (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (V W : WeilData (Fibre s.L ρ))
    (hj : (show s.L from V.j) *
        (q (ρ.toRingHom.comp σ₀) * star (q (ρ.toRingHom.comp σ₀))) = (show s.L from W.j))
    (u : Unit → Fibre s.L ρ) :
    s.otherPoint M B (g.rotated q hq) σ₀ h ρ (rationalImage V u) =
      s.otherPoint M B g σ₀ h ρ
        (rationalImage W ((show Fibre s.L ρ from (q (ρ.toRingHom.comp σ₀))⁻¹) • u)) := by
  let σ := ρ.toRingHom.comp σ₀
  let := B.isogeny.action
  have hn : (show Fibre s.L ρ from q σ) ≠ 0 := hq σ
  exact congrArg (B.exponential h σ).u
    (Axis.rational_rotation (places s.L ρ).symm (s.markedAxes M B) (B.C.regular σ)
      (s.direction_ne M B g σ) (s.direction_ne M B (g.rotated q hq) σ) V W hn hj
      (s.direction_rotation M B g σ₀ q hq marked ρ) u)

end Colmez.ChosenBottom.Stage
