import ColmezArithmetic.GoodCommonRatio
import ColmezArithmetic.GoodCommonUndo
import ColmezArithmetic.GoodReadingPolarization

/-!
# A displacement in the fixed norm power from the cleared analytic cell
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Ordinary Local.FrameReading MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val]) {U V : MvPowerSeries I ℂ}

theorem cleared_CM_norm {R : Type} [CommRing R] [StarRing R] {v : R} {n : ℕ}
    (hv : v * star v = n) (d : ℕ) :
    ((d : R) * v) * star ((d : R) * v) = ((d^2*n : ℕ) : R) := by
  rw [star_mul,star_natCast,Nat.cast_mul,Nat.cast_pow,← hv]
  ring

set_option maxHeartbeats 200000 in
omit [IsGalois ℚ K] in
theorem displacement_of_rescaled (h : B.Eigenchart)
    (hu : s.PoincareFrame M B p ι e (MvPowerSeries.map ξ.toRingHom U))
    {β : 𝓞 s.L} {n : ℕ} (he : β * star β = n)
    {d : ℕ} (hd : p.val.Coprime d)
    (hv : SmoothDisplacement (s.modelParameters M B p ι e)
      (MvPowerSeries.map ξ.toRingHom (rescale
       (scalars ξ.symm.toRingHom (s.integerAction M B p ι e ((d : 𝓞 s.L) * β))) U))
      (MvPowerSeries.map ξ.toRingHom (rescale (fun _ => (d : ℂ)) V))) :
    SmoothDisplacement (s.modelParameters M B p ι e)
      (MvPowerSeries.map ξ.toRingHom U ^ n) (MvPowerSeries.map ξ.toRingHom V) := by
  have hr := s.poincare_integer M B p ι e h hu (cleared_CM_norm he d)
  have hq : scalars ξ.toRingHom (fun _ : I => (d : ℂ)) = fun _ => (d : ℂ_[p.val]) := by
    funext i
    exact map_natCast ξ.toRingHom d
  rw [map_rescale,scalars_symm,map_rescale,hq] at hv
  exact displacement_cancel hd hr hv

end Colmez.ChosenBottom.Stage
