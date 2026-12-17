import SharedLean.Artin.Theta
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Conjugation of the theta integral

For a complex-valued theta series the conjugate Mellin integral
computes the contragredient side of the functional equation.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate
namespace SharedLean.Artin

theorem mellin_conjugate {f : ℝ → ℂ} {s m : ℂ} (h : HasMellin f (conj s) m) :
    HasMellin (fun t => conj (f t)) s (conj m) := by
  let v (t : ℝ) := (t : ℂ) ^ (conj s - 1) • f t
  have h₀ : Integrable v (volume.restrict (Ioi 0)) := h.1
  have he : (fun t : ℝ => conj (v t)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • conj (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ha : (t : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (le_of_lt ht)]
      exact Real.pi_ne_zero.symm
    have hc := Complex.conj_cpow (t : ℂ) (s - 1) ha
    rw [Complex.conj_ofReal, map_sub, map_one] at hc
    simp only [v, smul_eq_mul, map_mul, ← hc]
  constructor
  · exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp h₀).congr he
  · rw [← h.2, mellin, mellin, ← integral_conj]
    exact integral_congr_ae he.symm

theorem theta_conjugate (f : ℝ → ℂ) (t : ℝ) :
    theta (fun u => conj (f u)) t = conj (theta f t) := by
  simp [theta]

theorem inversion_conjugate {D : ℝ} {f : ℝ → ℂ} {ε : ℂ}
    (h : ∀ t : ℝ, 0 < t → theta f (D * t)⁻¹ = ε * conj (theta f t)) :
    ∀ t : ℝ, 0 < t → theta (fun u => conj (f u)) (D * t)⁻¹ = conj ε * theta f t := by
  intro t ht
  rw [theta_conjugate, h t ht, map_mul, starRingEnd_self_apply]

end SharedLean.Artin
