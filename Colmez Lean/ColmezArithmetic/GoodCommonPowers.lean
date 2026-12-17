import ColmezArithmetic.GoodPoweredBridge
import ColmezArithmetic.GoodPoweredFrame

/-!
# All powers of one Poincaré frame on the integral formal disc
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

open Local.Ordinary Local.Good Local.FrameReading MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    {ξ : ℂ ≃+* ℂ_[p.val]} {U : MvPowerSeries I ℂ}

omit [IsGalois ℚ K] in
theorem poincare_powers_of_reading
    (hr : ReadsPolarization ξ (s.modelParameters M B p ι e) (B.C.integralOrigin p ι).affine.universal
      U (s.integerAction M B p ι e) (fun z j => s.dualValueAt M B p ι (e j) z)
      (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data))) :
    s.PoincareFrame M B p ι e (MvPowerSeries.map ξ.toRingHom U) ∧
    ∀ n : ℕ, s.PoincareFrame M B p ι e (MvPowerSeries.map ξ.toRingHom U ^ n) := by
  refine ⟨s.poincareFrame_of_reading M B p ι e hr,fun n => ?_⟩
  rw [← map_pow]
  exact s.poincareFrame_of_reading M B p ι e (hr.pow n)

end Colmez.ChosenBottom.Stage
