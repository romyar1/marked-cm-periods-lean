import ColmezArithmetic.GoodReadingTaylor
import ColmezArithmetic.OrdinaryCube

/-!
# Taylor expansion of linear combinations on three independently varying copies
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries Colmez.Vacuum Ordinary

variable {I : Type} [Fintype I] {F : MvPowerSeries I ℂ} {f : (I → ℂ) → ℂ}

def combine (a b c : I → ℂ) (v : Triple I → ℂ) : I → ℂ := fun i =>
  a i * v (0,i) + b i * v (1,i) + c i * v (2,i)

theorem rayMap_pull (a b c : I → ℂ) (v : Triple I → ℂ) :
    rayMap v (pull a b c F) = rayMap (combine a b c v) F := by
  have hh : HasSubst (fun i => v i • (PowerSeries.X : PowerSeries ℂ)) :=
    hasSubst_of_constantCoeff_zero (fun _ => by simp [PowerSeries.X])
  rw [rayMap_apply,rayMap_apply,line_subst,line_subst,pull,substAlgHom_apply,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (linear_zero a b c)) hh]
  congr 1
  funext i
  simp only [linear,subst_add hh,subst_mul hh,subst_C,subst_X hh]
  simp only [combine,add_smul,mul_smul,MvPowerSeries.smul_eq_C_mul]

theorem Taylor.pullback (h : Taylor F f) (a b c : I → ℂ) :
    Taylor (pull a b c F) (fun v => f (combine a b c v)) := by
  have he (v : Triple I → ℂ) (z : ℂ) : combine a b c (z • v) = z • combine a b c v := by
    funext i
    simp only [combine,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro v
    simp only [he]
    exact h.analytic _
  intro v
  simp only [he,rayMap_pull,h.along]

end Colmez.Local.FrameReading
