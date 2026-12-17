import ColmezArithmetic.GoodPoweredSection
import ColmezArithmetic.GoodReadingData

/-!
# Passing from the algebraic comparison and one local section to the integral frame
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
    {ξ : ℂ ≃+* ℂ_[p.val]} {U V : MvPowerSeries I ℂ}

omit [IsGalois ℚ K] in
theorem poincareFrame_of_reading
    (hr : ReadsPolarization ξ (s.modelParameters M B p ι e) (B.C.integralOrigin p ι).affine.universal
      U (s.integerAction M B p ι e) (fun z j => s.dualValueAt M B p ι (e j) z)
      (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data))) :
    s.PoincareFrame M B p ι e (MvPowerSeries.map ξ.toRingHom U) :=
  ⟨by rw [constantCoeff_map,hr.origin,map_one],hr.cube_ratio,hr.rosati_ratio,hr.graph_ratio⟩

omit [IsGalois ℚ K] in
theorem smoothSection_of_read_displacement (h : B.Eigenchart)
    (hr : ReadsPolarization ξ (s.modelParameters M B p ι e) (B.C.integralOrigin p ι).affine.universal
      U (s.integerAction M B p ι e) (fun z j => s.dualValueAt M B p ι (e j) z)
      (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data)))
    (hc : SmoothDisplacement (s.modelParameters M B p ι e)
      (MvPowerSeries.map ξ.toRingHom U) (MvPowerSeries.map ξ.toRingHom V)) :
    s.SmoothSection M B p ι e (MvPowerSeries.map ξ.toRingHom V) := by
  obtain ⟨d,G,hd,hG,he⟩ := hc
  exact s.smoothSection_of_powered M B p ι e
    (s.smoothFrame_of_poincare M B p ι e h (s.poincareFrame_of_reading M B p ι e hr)) hd hG he

end Colmez.ChosenBottom.Stage
