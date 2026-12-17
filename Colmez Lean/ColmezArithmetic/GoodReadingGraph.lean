import ColmezArithmetic.GoodReadingTaylor

/-!
# The formal trace graph identity from the analytic multiplier
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries Filter
open scoped Topology

variable {I : Type} [Fintype I] {F G : MvPowerSeries I ℂ} {f g : (I → ℂ) → ℂ}

theorem Taylor.graph (h : Taylor F f) (h' : Taylor G g) (a : I → ℂ)
    (hf : f 0 ≠ 0) (hg : g 0 ≠ 0)
    (he : ∀ v : I → ℂ, ∀ᶠ z : ℂ in 𝓝 0,
      g (z • v) * f ((1+a) * (z • v)) * (f 0 * f 0) =
        g 0 * (f (z • v) * f (z • v) * f (a * (z • v)))) :
    normalized F ^ 2 * rescale a (normalized F) =
      normalized G * rescale (1+a) (normalized F) := by
  rw [pow_two]
  apply ((h.normalize.mul h.normalize).mul (h.normalize.scale a)).eq_of_germ
    (h'.normalize.mul (h.normalize.scale (1+a)))
  intro v
  filter_upwards [he v] with z hz
  field_simp
  linear_combination -hz

end Colmez.Local.FrameReading
