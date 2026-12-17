import ColmezArithmetic.GoodReadingGraph

/-!
# The graph consequence of a family of regular readings
-/

noncomputable section
namespace Colmez.Local.FrameReading

open MvPowerSeries Filter
open scoped Topology

variable {I : Type} {J : Type*} [Fintype I] {F : MvPowerSeries I ℂ} {f : (I → ℂ) → ℂ}

theorem Taylor.graph_of_frames (h : Taylor F f) (hf : F.constantCoeff ≠ 0)
    (a : I → ℂ) (R : MvPowerSeries I ℂ → Prop)
    (A : J → Prop) (g : J → (I → ℂ) → ℂ) (C : J → (I → ℂ) → Prop)
    (hA : ∃ j, A j)
    (hg : ∀ j, A j → ∃ G, R (normalized G) ∧ Taylor G (g j) ∧ g j 0 ≠ 0 ∧
      ∀ v : I → ℂ, ∀ᶠ z : ℂ in 𝓝 0, C j (z • v))
    (he : ∀ j, A j → ∀ w, C j w →
      g j w * f ((1+a) * w) * (f 0 * f 0) = g j 0 * (f w * f w * f (a * w))) :
    ∃ V, R V ∧ normalized F ^ 2 * rescale a (normalized F) = V * rescale (1+a) (normalized F) := by
  obtain ⟨j,hj⟩ := hA
  obtain ⟨G,hG,hg',hg₀,near⟩ := hg j hj
  refine ⟨_,hG,h.graph hg' a (by rw [← h.origin]; exact hf) hg₀ ?_⟩
  intro v
  filter_upwards [near v] with z hz
  exact he j hj (z • v) hz

end Colmez.Local.FrameReading
