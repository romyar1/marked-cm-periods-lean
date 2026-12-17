import ColmezArithmetic.GoodReadingPrincipalFrame

/-!
# An integral origin for the chosen rigidification

Containment of the whole zero section implies containment after
base change to every valuation ring, in the same local index.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {h : B.Eigenchart}
    (P : s.PrincipalFrames M B g σ₀ h)

open Local.FrameReading HodgeChart MvPowerSeries
attribute [local instance] Colmez.ChosenBottom.Stage.rayPrime

open Local.Good

def RigidOpen : Prop :=
  LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 B.L)))) ⟶ B.C.A).left (P.line.opens P.k)

theorem RigidOpen.integral {P : s.PrincipalFrames M B g σ₀ h} (hP : P.RigidOpen)
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val) :
    P.IntegralOpen p ι P.k := by
  let f : Over.mk (Spec.map (ofHom (integralAt p ι))) ⟶ Over.mk (𝟙 (Spec (of (𝓞 B.L)))) :=
    Over.homMk (Spec.map (ofHom (integralAt p ι))) (Category.comp_id _)
  unfold IntegralOpen
  rw [← comp_zero f]
  exact LandsIn.comp hP f.left

end Colmez.ChosenBottom.Stage.PrincipalFrames
