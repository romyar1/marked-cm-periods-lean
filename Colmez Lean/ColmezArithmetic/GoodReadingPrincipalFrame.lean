import ColmezArithmetic.GoodReadingPrincipal
import ColmezArithmetic.GoodReadingRegular
import ColmezArithmetic.GoodReadingMap
import ColmezArithmetic.GoodReadingLine
import ColmezArithmetic.SeparationTripleLines

/-!
# The analytic frame and the integral point on a common open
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
variable [IsGalois ℚ K] (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])

open Local.Good

/-- The input to the theta frame in the given order of the embeddings. -/
abbrev argument (_ : s.PrincipalFrames M B g σ₀ h) (e : I ≃ InfinitePlace s.L) :=
  input (M := M) (B := B) (g := g) (σ₀ := σ₀) e

omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem argument_zero : P.argument e 0 = 0 := input_zero e

omit [IsGalois ℚ K] [DecidableEq I] in
theorem argument_analytic : AnalyticAt ℂ (P.argument e) 0 :=
  scaled_analytic _ _

omit [IsGalois ℚ K] in
theorem represents (hξ : complexPlace p ι ξ = σ₀) :
    TaylorPoint (s.modelPoint M B p ι e ξ) (fun w => P.point (P.argument e w)) := by
  refine ⟨?_,P.taylor_point p ι e ξ hξ⟩
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact (P.covers.1 (P.argument e 0)).comp (P.argument_analytic e)

def IntegralOpen (i : P.I) : Prop :=
  LandsIn (0 : Over.mk (Spec.map (ofHom (integralAt p ι))) ⟶ B.C.A).left (P.line.opens i)

omit [IsGalois ℚ K] in
theorem integral_open : ∃ i, P.IntegralOpen p ι i :=
  P.line.exists_landsIn (0 : Over.mk (Spec.map (ofHom (integralAt p ι))) ⟶ B.C.A).left

omit [IsGalois ℚ K] in
theorem inside_complex (hξ : complexPlace p ι ξ = σ₀) {i : P.I} (hi : P.IntegralOpen p ι i) :
    LandsIn (P.point 0) (P.line.opens i) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  change LandsIn (P.R.chart.e 0).left _
  rw [map_zero]
  have hb : Spec.map (Local.FrameReading.complexBase (ofHom (integralAt p ι)) ξ) =
      New.Arakelov.complexBase σ₀ := by rw [← hξ]; rfl
  let f : Over.mk (New.Arakelov.complexBase σ₀) ⟶ Over.mk (Spec.map (ofHom (integralAt p ι))) :=
    Over.homMk (specMap (complexScalar ξ)) (by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      exact hb)
  rw [← comp_zero f]
  exact LandsIn.comp hi f.left

omit [IsGalois ℚ K] [DecidableEq I] in
theorem value_taylor {i : P.I} (hi : LandsIn (P.point 0) (P.line.opens i)) :
    ∃ F, Taylor F (fun w => P.value (P.argument e w) i) ∧ F.constantCoeff ≠ 0 := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have ha : AnalyticAt ℂ (fun z => P.value z i) (P.argument e 0) := by
    rw [P.argument_zero]
    exact P.R.F.analytic _ _ hi
  obtain ⟨F,hF⟩ := exists_taylor (ha.comp (P.argument_analytic e))
  refine ⟨F,hF,?_⟩
  rw [hF.origin,Function.comp_apply,P.argument_zero]
  exact P.R.F.nonzero _ _ hi

end Colmez.ChosenBottom.Stage.PrincipalFrames
