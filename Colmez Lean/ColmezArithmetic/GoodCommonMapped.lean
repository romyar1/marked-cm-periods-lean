import ColmezArithmetic.GoodCommonReading

/-!
# Smoothness of the cleared primitive jet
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

set_option maxHeartbeats 185000 in
omit [IsGalois ℚ K] in
theorem map_primitive_jet (hξ : complexPlace p ι ξ = σ₀)
    (hi : P.IntegralOpen p ι P.k)
    {F : MvPowerSeries (InfinitePlace s.L) ℂ}
    (hF : Taylor F (fun w => P.value (P.argument (Equiv.refl _) w) P.k))
    (β : 𝓞 s.L) {n : ℕ} (hn : n ≠ 0) (he : β * star β = n)
    {z : 𝔸f s.L} (hz : (fun _ : Unit => z) ∈ localPeriods Unit p.val
      (algebraMap s.L (𝔸f s.L) (star (β : s.L)))) :
    ∃ d : ℕ, p.val.Coprime d ∧
      SmoothDisplacement (s.modelParameters M B p ι (Equiv.refl _))
        (MvPowerSeries.map ξ.toRingHom (rescale
          (scalars ξ.symm.toRingHom (s.integerAction M B p ι (Equiv.refl _)
            ((d : 𝓞 s.L) * β))) (normalized F)))
        (MvPowerSeries.map ξ.toRingHom (rescale (fun _ => (d : ℂ))
          (primitiveJet β (s.direction M B g σ₀) (P.coefficient σ₀) z))) := by
  obtain ⟨d,hd,hv⟩ := P.read_primitive_jet p ι ξ hξ hi hF β hn he hz
  exact ⟨d,hd,hv.smooth⟩


end Colmez.ChosenBottom.Stage.PrincipalFrames
