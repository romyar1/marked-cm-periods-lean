import ColmezArithmetic.GoodPoweredBridge

/-!
# Single-cell reading data for a fixed terminal derivative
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
    (ξ : ℂ ≃+* ℂ_[p.val])

def CellData (V : MvPowerSeries I ℂ) : Prop :=
  ∃ U : MvPowerSeries I ℂ,
    let P := s.modelParameters M B p ι e
    let t := (B.C.integralOrigin p ι).affine.universal
    ReadsPolarization ξ P t U (s.integerAction M B p ι e)
      (fun z i => s.dualValueAt M B p ι (e i) z)
      (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data)) ∧
    ReadsCell ξ P t U V

omit [IsGalois ℚ K] in
theorem smoothSection_of_cell (h : B.Eigenchart)
    {V : MvPowerSeries I ℂ} (hc : s.CellData M B p ι e ξ V) :
    s.SmoothSection M B p ι e (MvPowerSeries.map ξ.toRingHom V) := by
  obtain ⟨U,hr⟩ := hc
  exact s.smoothSection_of_read_displacement M B p ι e h hr.1 hr.2.smooth

end Colmez.ChosenBottom.Stage
