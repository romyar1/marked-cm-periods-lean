import ColmezArithmetic.GoodTerminalReading
import ColmezArithmetic.GoodTerminalTransfer
import ColmezArithmetic.GoodTerminalTaylor
import ColmezArithmetic.GoodTerminalPrimitive
import ColmezArithmetic.GoodTerminalCMFactor
import ColmezArithmetic.GoodTerminalDilated
import ColmezArithmetic.TerminalCell

/-!
# A single finite-place pullback for the literal translated primitive vacuum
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


open Local.Good Local.Ordinary Terminal

omit [IsGalois ℚ K] in
theorem argument_unit (w : InfinitePlace s.L × Unit → ℂ) :
    P.argument (forgetUnit s.L) w = fun j => s.direction M B g σ₀ j.1 * w j := by
  funext j
  obtain ⟨v,⟨⟩⟩ := j
  rfl

set_option maxHeartbeats 760000 in
omit [IsGalois ℚ K] in
theorem smooth_primitive (hξ : complexPlace p ι ξ = σ₀)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hi : P.IntegralOpen p ι P.k)
    (δ : 𝓞 a.F) {n : ℕ} (hn : n ≠ 0)
    (he : algebraMap (𝓞 a.F) (𝓞 s.L) δ * star (algebraMap (𝓞 a.F) (𝓞 s.L) δ) = n)
    {z : 𝔸f s.L} (hz : (fun _ : Unit => z) ∈ localPeriods Unit p.val
      (algebraMap s.L (𝔸f s.L) (algebraMap (𝓞 a.F) (𝓞 s.L) δ : s.L))) :
    s.SmoothSection M B p ι (forgetUnit s.L)
      (MvPowerSeries.map ξ.toRingHom ((stdSpace s.L Unit).jetSeriesPi
        (fun i => Φ i (star (algebraMap (𝓞 a.F) (𝓞 s.L) δ : s.L)) * s.direction M B g σ₀ i)
        (primitive s.L (P.coefficient σ₀) z))) := by
  let b := algebraMap (𝓞 a.F) (𝓞 s.L) δ
  obtain ⟨γ,d,hd,hγ,hf⟩ := primitive_cleared (P.coefficient σ₀) b hz
  have hd' : d ≠ 0 := by
    intro hz'
    exact (p.property.coprime_iff_not_dvd.mp hd) (hz' ▸ dvd_zero _)
  have hn' : d ^ 2 * n ≠ 0 := Nat.mul_ne_zero (pow_ne_zero 2 hd') hn
  let β := (d : 𝓞 a.F) * star δ
  obtain ⟨h₁,h₂⟩ := s.bottom_dilation_norm δ he d
  apply s.smoothSection_of_dilated_cell M B p ι (forgetUnit s.L) ξ β h hd h₁ hn'
  apply P.localCMCell_of_extended p ι (forgetUnit s.L) ξ hξ hj hi β
  apply P.extended_shift p ι (forgetUnit s.L) ξ hξ hi (s.bottomScalar β) hn' h₂ γ
  · unfold β
    rw [s.bottom_dilation]
    exact hγ
  have ht := cleared_jet_taylor b (s.direction M B g σ₀) d
    (primitive_finite (P.coefficient σ₀) z)
  rw [hf] at ht
  unfold β
  simp only [s.bottom_dilation,P.argument_unit]
  exact ht


end Colmez.ChosenBottom.Stage.PrincipalFrames
