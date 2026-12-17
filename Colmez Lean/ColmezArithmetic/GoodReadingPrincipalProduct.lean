import ColmezArithmetic.GoodReadingPrincipalAction
import ColmezArithmetic.GoodReadingProduct
import ColmezArithmetic.GoodReadingOpens
import ColmezArithmetic.SeparationTripleStage

/-!
# The threefold Taylor point in the integral principal polarization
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

open Local.Good Local.Ordinary Local.SmoothChart Local.SeriesPoint
open scoped MonoidalCategory Topology

abbrev inputs (v : Local.Ordinary.Triple I → ℂ) : Fin 3 → TorusSpace s.L :=
  fun k => P.argument e (slice k v)

omit [IsGalois ℚ K] [DecidableEq I] [Fintype I] in
theorem inputs_zero : P.inputs e 0 = 0 := by
  funext k
  exact P.argument_zero e

set_option maxHeartbeats 850000 in
omit [IsGalois ℚ K] in
theorem product_represents (hξ : complexPlace p ι ξ = σ₀) :
    TaylorPoint (transported ξ (triple_zero (s.modelParameters M B p ι e).zero)
        (Local.FrameReading.three (B.C.integralOrigin p ι).affine.universal)).left
      (fun w => P.triplePoint (P.inputs e w)) := by
  subst σ₀
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact TaylorPoint.threefold ξ (s.modelParameters M B p ι e).zero
    (t := (B.C.integralOrigin p ι).affine.universal)
    (fun v => P.R.chart.e (P.argument e v)) (P.represents p ι e ξ rfl)

set_option maxHeartbeats 700000 in
omit [IsGalois ℚ K] in
theorem product_frame (hξ : complexPlace p ι ξ = σ₀)
    {J : Type} {L : LineBundle (Refinement.Triple B.C.A).left J}
    {u : J → PointFn (Refinement.Triple B.C.A).left} (hu : L.IsFrame u)
    {j : J}
    (hi : LandsIn (0 : Over.mk (Spec.map (ofHom (integralAt p ι))) ⟶
      Refinement.Triple B.C.A).left (L.opens j)) :
    ∃ G, ReadsFrame ξ (triple_zero (s.modelParameters M B p ι e).zero)
          (Local.FrameReading.three (B.C.integralOrigin p ι).affine.universal) (normalized G) ∧
      Taylor G (fun w => u j (of ℂ) (P.triplePoint (P.inputs e w))) ∧
      u j (of ℂ) (P.triplePoint (P.inputs e 0)) ≠ 0 ∧
      ∀ v : Local.Ordinary.Triple I → ℂ, ∀ᶠ z : ℂ in 𝓝 0,
        LandsIn (P.triplePoint (P.inputs e (z • v))) (L.opens j) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have hr := P.product_represents p ι e ξ hξ
  have hx : LandsIn (P.triplePoint (P.inputs e 0)) (L.opens j) := by
    rw [P.inputs_zero]
    change LandsIn (tripleMap P.R.chart.e 0).left _
    rw [map_zero]
    have hb : Spec.map (Local.FrameReading.complexBase (ofHom (integralAt p ι)) ξ) =
        New.Arakelov.complexBase σ₀ := by rw [← hξ]; rfl
    let f : Over.mk (New.Arakelov.complexBase σ₀) ⟶ Over.mk (Spec.map (ofHom (integralAt p ι))) :=
      Over.homMk (specMap (complexScalar ξ)) (by
        change Spec.map _ ≫ Spec.map _ = _
        rw [← Spec.map_comp]
        exact hb)
    rw [← comp_zero f]
    exact hi.comp f.left
  have hy := three_in_open (B.C.integralOrigin p ι).affine.universal_based hi
  let y := Local.FrameReading.three (B.C.integralOrigin p ι).affine.universal
  let hu₀ := triple_zero (s.modelParameters M B p ι e).zero
  have ht : LandsIn (transported ξ hu₀ y).left (L.opens j) :=
    hy.comp (changeToComplex (ofHom (integralAt p ι)) ξ hu₀).left
  exact ⟨u j _ (transported ξ hu₀ y).left,⟨J,L,u,j,hu,hy,rfl⟩,
    hr.regular (hu.1.1 j) hx ht,(hu.2 j _ _ hx).ne_zero,hr.near hx⟩

end Colmez.ChosenBottom.Stage.PrincipalFrames
