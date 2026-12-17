import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Paired theta inversion and the completed functional equation

The two theta series can have different complex coefficients. In
particular this form of the Mellin argument retains the distinction
between a character and its dual.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace SharedLean.Artin

def theta (f : ℝ → ℂ) (u : ℝ) : ℂ := Real.sqrt u * f u

variable {D : ℝ} {f g : ℝ → ℂ} {ε : ℂ}

theorem theta_unscaled (hD : 0 < D)
    (h : ∀ t : ℝ, 0 < t → theta f (D * t)⁻¹ = ε * theta g t)
    (t : ℝ) (ht : 0 < t) :
    f (D * t)⁻¹ = (ε * (Real.sqrt D : ℂ)) • ((t : ℂ) ^ (1 : ℂ) • g t) := by
  have he := h t ht
  rw [theta, theta, Real.sqrt_inv, Real.sqrt_mul hD.le, Complex.ofReal_inv, Complex.ofReal_mul] at he
  have hne : (Real.sqrt D : ℂ) * Real.sqrt t ≠ 0 := by
    exact_mod_cast (mul_pos (Real.sqrt_pos.mpr hD) (Real.sqrt_pos.mpr ht)).ne'
  have h' := congrArg (((Real.sqrt D : ℂ) * Real.sqrt t) * ·) he
  rw [mul_inv_cancel_left₀ hne] at h'
  have ht' : (Real.sqrt t : ℂ) * Real.sqrt t = t := by exact_mod_cast Real.mul_self_sqrt ht.le
  rw [h', Complex.cpow_one, smul_eq_mul, smul_eq_mul]
  linear_combination (ε * (Real.sqrt D : ℂ) * g t) * ht'

theorem mellin_reflection (hD : 0 < D)
    (h : ∀ t : ℝ, 0 < t → theta f (D * t)⁻¹ = ε * theta g t) (s : ℂ) :
    mellin f s = ε * (Complex.exp ((1 / 2 - s) * Real.log D) * mellin g (1 - s)) := by
  have hd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hi := mellin_comp_mul_left (fun u : ℝ => f u⁻¹) (-s) hD
  rw [mellin_comp_inv, neg_neg, smul_eq_mul] at hi
  have he : (D : ℂ) ^ s * mellin f s =
      (ε * (Real.sqrt D : ℂ)) * mellin g (1 - s) := by
    rw [← hi, show 1 - s = -s + 1 by ring, ← mellin_cpow_smul, ← smul_eq_mul, ← mellin_const_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact congrArg ((t : ℂ) ^ (-s - 1) • ·) (theta_unscaled hD h t ht)
  have hs : (Real.sqrt D : ℂ) = (D : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hD.le]
    norm_num
  apply mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hd) : (D : ℂ) ^ s ≠ 0)
  rw [he, hs, Complex.ofReal_log hD.le, mul_comm (1 / 2 - s), ← Complex.cpow_def_of_ne_zero hd]
  have hp : (D : ℂ) ^ s * (D : ℂ) ^ (1 / 2 - s) = (D : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hd, add_sub_cancel]
  rw [← hp]
  ring

theorem germ_of_right {F H : ℂ → ℂ} (hf : AnalyticAt ℂ F 0) (hh : AnalyticAt ℂ H 0)
    (he : ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = H s) : F =ᶠ[𝓝 0] H := by
  refine (hf.eventually_eq_or_eventually_ne hh).resolve_right ?_
  intro hn
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' _ _ Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h₁, h₂, h₃⟩ := ((ht.eventually (eventually_nhdsWithin_iff.mp hn)).and
    (hpos.and (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)
      |>.filter_mono nhdsWithin_le_nhds))).exists
  exact h₁ (Complex.ofReal_ne_zero.mpr (ne_of_gt h₂)) (he _ h₂ h₃)

end SharedLean.Artin
