import ColmezArithmetic.GoodReadingRestriction
import ColmezArithmetic.GoodReading

/-!
# Taylor calculus for normalized readings in a complex frame
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries Colmez.Vacuum Filter
open scoped Topology

variable {I : Type} [Fintype I] {F G : MvPowerSeries I ℂ} {f g : (I → ℂ) → ℂ}

/-- The given power series is the Taylor series along all complex lines. -/
structure Taylor (F : MvPowerSeries I ℂ) (f : (I → ℂ) → ℂ) : Prop where
  analytic : ∀ v : I → ℂ, AnalyticAt ℂ (fun z : ℂ => f (z • v)) 0
  along : ∀ v, rayMap v F = taylorAtZero (fun z : ℂ => f (z • v))

theorem exists_taylor (hf : AnalyticAt ℂ f 0) : ∃ F, Taylor F f := by
  obtain ⟨F,hF⟩ := exists_lineTaylor hf
  refine ⟨F,fun v => ?_,hF⟩
  have h : AnalyticAt ℂ f ((0 : ℂ) • v) := by simpa using hf
  exact h.comp (f := fun z : ℂ => z • v) (analyticAt_id.smul analyticAt_const)

namespace Taylor

theorem origin (h : Taylor F f) : F.constantCoeff = f 0 := by
  rw [← rayMap_zero 0,h.along,constantCoeff_taylorAtZero,zero_smul]

theorem eq_of_germ (h : Taylor F f) (h' : Taylor G g)
    (hg : ∀ v : I → ℂ, ∀ᶠ z : ℂ in 𝓝 0, f (z • v) = g (z • v)) : F = G := by
  apply lines_determine
  intro v
  change rayMap v F = rayMap v G
  rw [h.along,h'.along]
  exact taylor_eq_of_germ (hg v)

theorem mul (h : Taylor F f) (h' : Taylor G g) :
    Taylor (F*G) (fun v => f v * g v) := by
  refine ⟨fun v => (h.analytic v).mul (h'.analytic v),fun v => ?_⟩
  rw [map_mul,h.along,h'.along]
  exact (taylorAtZero_mul (h.analytic v) (h'.analytic v)).symm

theorem constant (x : ℂ) : Taylor (C x : MvPowerSeries I ℂ) (fun _ => x) := by
  refine ⟨fun _ => analyticAt_const,fun v => ?_⟩
  rw [rayMap_C,taylorAtZero_const]

theorem scale (h : Taylor F f) (a : I → ℂ) :
    Taylor (rescale a F) (fun v => f (a * v)) := by
  have he (v : I → ℂ) (z : ℂ) : a * (z • v) = z • (a*v) := by
    funext i
    simp [mul_left_comm]
  constructor
  · intro v
    simp only [he]
    exact h.analytic (a*v)
  intro v
  simp only [he]
  rw [← h.along,rayMap_apply,rayMap_apply,line,line,rescale_rescale]

theorem normalize (h : Taylor F f) :
    Taylor (normalized F) (fun v => (f 0)⁻¹ * f v) := by
  rw [normalized,h.origin]
  exact (constant _).mul h

end Taylor

end Colmez.Local.FrameReading
