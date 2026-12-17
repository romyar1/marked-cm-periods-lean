import ColmezArithmetic.TateCommonScale
import ColmezArithmetic.BostMean

/-!
# Keeping the original chart at the distinguished embedding

The product of the conjugates of a nonzero algebraic integer has
absolute value at least one. Hence the identity bottom factor
already minimizes the sum of absolute values.
-/
noncomputable section
open New NumberField Real Module
open scoped Classical
namespace Colmez.Vacuum
variable (F : Type) [Field F] [CMType F]

namespace BottomFactor
def trivialFactor : BottomFactor F where
  b := 1
  t := 1
  ne := one_ne_zero
  real := star_one _
  congruent := ⟨0,by simp⟩
  polarized := by simp

theorem trivial_minimal : (trivialFactor F).Minimal := by
  intro y _ _ _
  have hy : (y.t : F) ≠ 0 := by exact_mod_cast y.ne
  have hlog : 0 ≤ ∑ σ : F →+* ℂ, log ‖σ (y.t : F)‖ := by
    have h := Arch.mean_log_nonneg_of_integral y.t.property hy
    rw [Arch.mean, Embeddings.card] at h
    have hd : 0 < (finrank ℚ F : ℝ) := by exact_mod_cast finrank_pos
    have hsum' := (le_div_iff₀ hd).mp h
    rw [zero_mul] at hsum'
    exact hsum'
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (σ : F →+* ℂ) _ =>
    log_le_sub_one_of_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr hy)))
  rw [Finset.sum_sub_distrib] at hsum
  change size ((1 : 𝓞 F) : F) ≤ _
  simpa [size] using sub_nonneg.mp (hlog.trans hsum)

end BottomFactor

variable (E : Type) [Field E] [CMType E] [Algebra F E]

def ChartScale.identity : ChartScale F E 1 where
  q := 1
  ne := one_ne_zero
  p := BottomFactor.trivialFactor F
  minimal := BottomFactor.trivial_minimal F
  norm := by simp [BottomFactor.trivialFactor]
  d := 0
  congruent := by simp

theorem scales_with_origin {ι : Type*} (i₀ : ι) (t : ι → E) (h₀ : t i₀ = 1)
    (h : ∀ i, Nonempty (ChartScale F E (t i))) :
    ∃ b : ∀ i, ChartScale F E (t i), (b i₀).q = 1 := by
  have hi : ∃ b : ChartScale F E (t i₀), b.q = 1 := by
    rw [h₀]
    exact ⟨ChartScale.identity F E,rfl⟩
  obtain ⟨b,hb⟩ := hi
  exact ⟨Function.update (fun i => (h i).some) i₀ b,by rw [Function.update_self,hb]⟩

end Colmez.Vacuum
