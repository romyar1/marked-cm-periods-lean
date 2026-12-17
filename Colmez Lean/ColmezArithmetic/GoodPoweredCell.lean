import ColmezArithmetic.GoodReadingAnalyticMatrices
import ColmezArithmetic.GoodPoweredFrame
import ColmezArithmetic.GoodPoweredData

/-!
# One analytic section in an arbitrary power of the principal theta frame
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

open Local.Good Local.Ordinary Scales

set_option maxHeartbeats 500000 in
omit [IsGalois ℚ K] in
theorem cellData_of_analyticCell
    (hξ : complexPlace p ι ξ = σ₀)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {i : P.I} (hi : P.IntegralOpen p ι i) (N : ℕ) {V : MvPowerSeries I ℂ}
    (hv : AnalyticCell (fun w => P.point (P.argument e w))
        (fun w => ((P.value 0 i)⁻¹ * P.value (P.argument e w) i) ^ N)
        (ofHom (integralAt p ι)) V) :
    s.CellData M B p ι e ξ V := by
  obtain ⟨F,hF,_⟩ := P.value_taylor e (P.inside_complex p ι ξ hξ hi)
  have hn := hF.normalize
  rw [P.argument_zero] at hn
  refine ⟨(normalized F)^N,
    (P.polarization p ι e ξ hξ hj hi hF).pow N,?_⟩
  exact hv.read (B.C.integralOrigin p ι).affine.universal_based
      (P.represents p ι e ξ hξ) (hn.power N)


omit [IsGalois ℚ K] in
theorem smoothSection_of_analyticCell
    (hξ : complexPlace p ι ξ = σ₀)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {i : P.I} (hi : P.IntegralOpen p ι i) (N : ℕ) {V : MvPowerSeries I ℂ}
    (hv : AnalyticCell (fun w => P.point (P.argument e w))
        (fun w => ((P.value 0 i)⁻¹ * P.value (P.argument e w) i) ^ N)
        (ofHom (integralAt p ι)) V) :
    s.SmoothSection M B p ι e (MvPowerSeries.map ξ.toRingHom V) := by
  exact s.smoothSection_of_cell M B p ι e ξ h (P.cellData_of_analyticCell p ι e ξ hξ hj hi N hv)

end Colmez.ChosenBottom.Stage.PrincipalFrames
