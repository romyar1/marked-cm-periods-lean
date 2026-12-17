import ColmezArithmetic.GoodLocalRational
import ColmezArithmetic.GoodPoweredTransfer
import ColmezArithmetic.GoodReadingPrincipalMatrices

/-!
# The translated principal section on the extended model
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


open Local.Good Local.Ordinary

set_option maxHeartbeats 920000 in
omit [IsGalois ℚ K] in
theorem extended_shift (hξ : complexPlace p ι ξ = σ₀)
    (hi : P.IntegralOpen p ι P.k)
    (β : 𝓞 s.L) {n : ℕ} (hn : n ≠ 0) (he : star β * β = n)
    (γ : Unit → s.L) (hγ : (star β : s.L) • γ ∈ idealLattice s.L Unit)
    {V : MvPowerSeries I ℂ}
    (hV : Taylor V (fun w => ratShift γ (sectionFn s.L (P.coefficient σ₀))
      (diagonal β (P.argument e w)))) :
    ExtendedCell ξ (s.modelParameters M B p ι e) (B.C.integralOrigin p ι).affine.universal
      (fun w => P.value (diagonal β (P.argument e w)) P.k) V := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have hb : specMap (complexScalar ξ) ≫ Spec.map (ofHom (integralAt p ι)) =
      New.Arakelov.complexBase σ₀ := by
    rw [← Spec.map_comp,← hξ]
    rfl
  let H := ofBasis P.line P.basis
  have pol := polarized_integral (B := B.C) H σ₀ (E := s.L) P.polarized
  have hk : ∀ z, ∃ j, LandsIn (P.point z) (P.line.opens j) ∧
      sectionFn s.L (P.coefficient σ₀) z = P.value z j * H.S.val j (of ℂ) (P.point z) := by
    intro z
    refine ⟨P.R.chart.index z,P.R.chart.inside z,?_⟩
    rw [P.origin]
    exact congrFun P.R.evaluates.symm z
  exact rational_cell P.R.chart.e P.R.F (fun z hz => (P.R.chart.kernel z).mpr hz)
    P.R.automorphy P.covers.1 β (pol.2 β) (P.equivariant β) (P.argument e)
    (P.argument_analytic e) (P.argument_zero e) ξ (s.modelParameters M B p ι e)
    (B.C.integralOrigin p ι).affine.universal hb (P.represents p ι e ξ hξ) hn he γ hγ
    H.S (sectionFn s.L (P.coefficient σ₀)) hk hi P.R.inside hV


end Colmez.ChosenBottom.Stage.PrincipalFrames
