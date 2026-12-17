import ColmezArithmetic.GoodReadingPull

/-!
# Normalizing the analytic cube and Rosati identities
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries Colmez.Vacuum Ordinary Filter
open scoped Topology

variable {I : Type} [Fintype I] {F : MvPowerSeries I ℂ}
    {G : MvPowerSeries (Triple I) ℂ} {f : (I → ℂ) → ℂ} {g : (Triple I → ℂ) → ℂ}

omit [Fintype I] in
private theorem combine_eq (a b c : I → ℂ) (v : Triple I → ℂ) :
    combine a b c v = a * (fun i => v (0,i)) + b * (fun i => v (1,i)) +
      c * (fun i => v (2,i)) := rfl

theorem Taylor.cube (h : Taylor F f) (h' : Taylor G g) (hf : f 0 ≠ 0) (hg : g 0 ≠ 0)
    (he : ∀ v : Triple I → ℂ, ∀ᶠ z : ℂ in 𝓝 0,
      let x := fun i => (z • v) (0,i)
      let y := fun i => (z • v) (1,i)
      let w := fun i => (z • v) (2,i)
      g (z • v) * (f (x+y) * f (x+w) * f (y+w) * f 0) =
        g 0 * (f (x+y+w) * f x * f y * f w)) :
    Cube (normalized F) (normalized G) := by
  let U := h.normalize
  apply (((U.pullback 1 1 1).mul (U.pullback 1 0 0)).mul (U.pullback 0 1 0) |>.mul
    (U.pullback 0 0 1)).eq_of_germ
      (((h'.normalize.mul (U.pullback 1 1 0)).mul (U.pullback 1 0 1)).mul (U.pullback 0 1 1))
  intro v
  filter_upwards [he v] with z hz
  simp only [combine_eq,one_mul,zero_mul,zero_add,add_zero]
  field_simp
  linear_combination -hz

theorem Taylor.adjoint (h : Taylor F f) (h' : Taylor G g) (a b : I → ℂ)
    (hf : f 0 ≠ 0) (hg : g 0 ≠ 0)
    (he : ∀ v : Triple I → ℂ, ∀ᶠ z : ℂ in 𝓝 0,
      let x := fun i => (z • v) (0,i)
      let y := fun i => (z • v) (1,i)
      g (z • v) * (f (x+b*y) * f (a*x) * f y) =
        g 0 * (f (a*x+y) * f x * f (b*y))) :
    Adjunction (normalized F) (normalized G) a b := by
  let U := h.normalize
  apply (((U.pullback a 1 0).mul (U.pullback 1 0 0)).mul (U.pullback 0 b 0)).eq_of_germ
    (((h'.normalize.mul (U.pullback 1 b 0)).mul (U.pullback a 0 0)).mul (U.pullback 0 1 0))
  intro v
  filter_upwards [he v] with z hz
  simp only [combine_eq,one_mul,zero_mul,zero_add,add_zero]
  field_simp
  linear_combination -hz

end Colmez.Local.FrameReading
