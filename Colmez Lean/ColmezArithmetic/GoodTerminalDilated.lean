import ColmezArithmetic.GoodTerminalUnscale
import ColmezArithmetic.GoodPoweredTransfer

/-!
# The local CM cell criterion with a denominator prime to p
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
    (ξ : ℂ ≃+* ℂ_[p.val]) (β : 𝓞 a.F)

omit [IsGalois ℚ K] in
theorem smoothSection_of_dilated_cell (h : B.Eigenchart)
    {d : ℕ} (hd : p.val.Coprime d)
    {n : ℕ} (he : β * star β = n) (hn : n ≠ 0)
    {V : MvPowerSeries I ℂ} (hc : s.LocalCMCell M B p ι e ξ β (rescale (fun _ => (d : ℂ)) V)) :
    s.SmoothSection M B p ι e (MvPowerSeries.map ξ.toRingHom V) := by
  obtain ⟨U,hr⟩ := hc
  have hv := hr.2.smooth
  have hq : scalars ξ.toRingHom (fun _ : I => (d : ℂ)) = fun _ => (d : ℂ_[p.val]) := by
    funext i
    exact map_natCast ξ.toRingHom d
  rw [map_rescale,scalars_symm,map_rescale,hq] at hv
  exact s.smoothSection_of_cm_dilated M B p ι e h hd
    (s.poincareFrame_of_reading M B p ι e hr.1) β he hn hv

end Colmez.ChosenBottom.Stage
