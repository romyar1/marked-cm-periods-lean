import ColmezArithmetic.GoodReadingMatrix
import ColmezArithmetic.GoodSmoothRatio

/-!
# Absorbing a prime-to-p dilation in the exponent of a single fixed frame
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New MvPowerSeries Good Ordinary

variable {p : ℕ} [Fact p.Prime] {I T : Type} [Fintype I] [Fintype T]
    {P : Parameters I T p} {U W V : MvPowerSeries I ℂ_[p]}

omit [Fintype I] in
theorem displacement_cancel {n m : ℕ} (hm : p.Coprime m)
    (hW : SmoothRatio P W (U ^ (m^2*n)))
    (hv : SmoothDisplacement P W (rescale (fun _ => (m : ℂ_[p])) V)) :
    SmoothDisplacement P (U^n) V := by
  obtain ⟨G,_,hG,hg⟩ := hW
  obtain ⟨d,H,hd,hH,hh⟩ := hv
  rw [hg,mul_pow,← pow_mul,mul_comm (G ^ _),mul_assoc,rescale_rescale] at hh
  have e₀ : (fun _ : I => (m : ℂ_[p])) * (fun _ => (d : ℂ_[p])) =
      (fun _ => ((m*d : ℕ) : ℂ_[p])) := by ext; simp
  have he : m^2*n*d^2 = n*(m*d)^2 := by ring
  rw [e₀,he,pow_mul] at hh
  exact ⟨m*d,_,hm.mul_right hd,(SmoothChart.functions _ _).mul_mem
    ((SmoothChart.functions _ _).pow_mem hG _) hH,hh⟩


end Colmez.Local.FrameReading
