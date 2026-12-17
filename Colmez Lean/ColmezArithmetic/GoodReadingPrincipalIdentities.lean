import ColmezArithmetic.GoodReadingPrincipalProduct
import ColmezArithmetic.GoodReadingCubeCalc

/-!
# The cube and adjunction equations for the Taylor series of the principal frame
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

open Local.Good Local.Ordinary Local.SmoothChart Filter
open scoped Topology

set_option maxHeartbeats 320000 in
omit [IsGalois ℚ K] in
theorem formal_cube (hξ : complexPlace p ι ξ = σ₀)
    {i : P.I} (hi : P.IntegralOpen p ι i)
    {F : MvPowerSeries I ℂ} (hF : Taylor F (fun w => P.value (P.argument e w) i))
    (hF₀ : F.constantCoeff ≠ 0) :
    ∃ V, ReadsFrame ξ (triple_zero (s.modelParameters M B p ι e).zero)
      (Local.FrameReading.three (B.C.integralOrigin p ι).affine.universal) V ∧
        Cube (normalized F) V := by
  obtain ⟨u,hu⟩ := P.cube_frame
  obtain ⟨G,hG,hg,hg₀,near⟩ := P.product_frame p ι e ξ hξ hu (cube_zero P.line hi)
  have h₀ := P.inside_complex p ι ξ hξ hi
  refine ⟨_,hG,hF.cube hg (by rw [← hF.origin]; exact hF₀) hg₀ ?_⟩
  intro v
  filter_upwards [near v] with z hz
  dsimp only
  rw [P.inputs_zero,P.argument_zero]
  simp only [P.argument_add]
  exact (P.cube_reading hu i h₀ _ hz).symm

set_option maxHeartbeats 320000 in
omit [IsGalois ℚ K] in
theorem formal_rosati (hξ : complexPlace p ι ξ = σ₀)
    {i : P.I} (hi : P.IntegralOpen p ι i)
    {F : MvPowerSeries I ℂ} (hF : Taylor F (fun w => P.value (P.argument e w) i))
    (hF₀ : F.constantCoeff ≠ 0) (z : 𝓞 s.L) :
    ∃ V, ReadsFrame ξ (triple_zero (s.modelParameters M B p ι e).zero)
      (Local.FrameReading.three (B.C.integralOrigin p ι).affine.universal) V ∧
        Adjunction (normalized F) V
          (scalars ξ.symm.toRingHom (s.integerAction M B p ι e z))
          (scalars ξ.symm.toRingHom (fun j => s.dualValueAt M B p ι (e j) z)) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  obtain ⟨u,hu⟩ := P.rosati_frame z
  obtain ⟨G,hG,hg,hg₀,near⟩ := P.product_frame p ι e ξ hξ hu (rosati_zero P.line z (star z) hi)
  have h₀ := P.inside_complex p ι ξ hξ hi
  have hb : (fun j => s.dualValueAt M B p ι (e j) z) = s.integerAction M B p ι e (star z) := rfl
  rw [hb]
  refine ⟨_,hG,hF.adjoint hg _ _ (by rw [← hF.origin]; exact hF₀) hg₀ ?_⟩
  intro v
  filter_upwards [near v] with c hz
  dsimp only
  rw [P.inputs_zero]
  simp only [P.argument_add,P.action_input p ι e ξ hξ]
  exact (P.rosati_reading z hu i h₀ _ hz).symm

end Colmez.ChosenBottom.Stage.PrincipalFrames
