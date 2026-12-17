import ColmezArithmetic.GoodPoweredBridge

/-!
# Derivative integrality in the pullback frame of a CM similitude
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
    {U V : MvPowerSeries I ℂ_[p.val]}

omit [IsGalois ℚ K] in
theorem smoothSection_of_cm_displacement (h : B.Eigenchart)
    (hU : s.PoincareFrame M B p ι e U)
    (β : 𝓞 a.F) {n : ℕ} (he : β * star β = n) (hn : n ≠ 0)
    (hv : SmoothDisplacement (s.modelParameters M B p ι e)
      (rescale (s.bottomAction M B p ι e β) U) V) :
    s.SmoothSection M B p ι e V := by
  obtain ⟨G,_,hG,hg⟩ := s.poincare_similitudes M B p ι e h hU β n he hn
  obtain ⟨d,H,hd,hH,hh⟩ := hv
  rw [hg,mul_pow,← pow_mul,mul_comm (G ^ _),mul_assoc] at hh
  exact s.smoothSection_of_powered M B p ι e
    (s.smoothFrame_of_poincare M B p ι e h hU) hd
    ((Local.SmoothChart.functions _ _).mul_mem
      ((Local.SmoothChart.functions _ _).pow_mem hG _) hH) hh

end Colmez.ChosenBottom.Stage
