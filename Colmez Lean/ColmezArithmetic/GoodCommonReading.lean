import ColmezArithmetic.GoodCommonJet
import ColmezArithmetic.GoodTerminalReading

/-!
# Reading every cleared primitive jet in the same principal frame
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

set_option maxHeartbeats 725000 in
omit [IsGalois ℚ K] in
theorem read_primitive_jet (hξ : complexPlace p ι ξ = σ₀)
    (hi : P.IntegralOpen p ι P.k)
    {F : MvPowerSeries (InfinitePlace s.L) ℂ}
    (hF : Taylor F (fun w => P.value (P.argument (Equiv.refl _) w) P.k))
    (β : 𝓞 s.L) {n : ℕ} (hn : n ≠ 0) (he : β * star β = n)
    {z : 𝔸f s.L} (hz : (fun _ : Unit => z) ∈ localPeriods Unit p.val
      (algebraMap s.L (𝔸f s.L) (star (β : s.L)))) :
    ∃ d : ℕ, p.val.Coprime d ∧
      ReadsCell ξ (s.modelParameters M B p ι (Equiv.refl _))
        (extendDisc (B.C.integralOrigin p ι).affine.universal)
        (rescale (scalars ξ.symm.toRingHom (s.integerAction M B p ι (Equiv.refl _)
          ((d : 𝓞 s.L) * β))) (normalized F))
        (rescale (fun _ => (d : ℂ)) (primitiveJet β (s.direction M B g σ₀) (P.coefficient σ₀) z)) := by
  obtain ⟨γ,d,hd,hγ,ht⟩ := primitive_expansion β (s.direction M B g σ₀) (P.coefficient σ₀) hz
  have hd' : d ≠ 0 := fun h₀ => (p.property.coprime_iff_not_dvd.mp hd) (h₀ ▸ dvd_zero _)
  have hn' : d^2*n ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hd') hn
  let a := (d : 𝓞 s.L) * β
  have ha : star a * a = ((d^2*n : ℕ) : 𝓞 s.L) := by
    unfold a
    rw [star_mul,star_natCast,Nat.cast_mul,Nat.cast_pow,← he]
    ring
  have hc := P.extended_shift p ι (Equiv.refl _) ξ hξ hi a hn' ha γ hγ ht
  refine ⟨d,hd,hc.read _ _ _ _ _ (B.C.integralOrigin p ι).affine.universal_based ?_⟩
  have hq := hF.normalize
  rw [P.argument_zero,P.value_zero,inv_one] at hq
  have hs := hq.scale (scalars ξ.symm.toRingHom (s.integerAction M B p ι (Equiv.refl _) a))
  simp only [P.action_input p ι (Equiv.refl _) ξ hξ,one_mul] at hs
  exact hs


end Colmez.ChosenBottom.Stage.PrincipalFrames
