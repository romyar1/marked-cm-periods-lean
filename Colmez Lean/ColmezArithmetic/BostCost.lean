import Colmez.Scales

/-!
# Divisibility of conductors and the quadratic normalization allowance
-/

noncomputable section
namespace Colmez.Vacuum

open Real Scales

theorem conductor_dvd {x y : ℕ} (hx : 1 ≤ x) (hy : x ≤ y) (Q : ℕ) :
    q Q x ∣ q Q y := by
  have hs : s x ≤ s y := by
    have hx' : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    exact Nat.mul_le_mul_left _ (Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ))
      (Real.sqrt_pos.mpr hx') (Real.sqrt_le_sqrt (Nat.cast_le.mpr hy))))
  exact mul_dvd_mul dvd_rfl (mul_dvd_mul (pow_dvd_pow _ hs)
    (pow_dvd_pow _ (Nat.add_le_add_right (Nat.log_mono_right hs) _)))

theorem pull_cost {f g q d : ℕ} (hf : f ≤ g * q) (hq : 0 < q) (hd : 0 < d) (H : ℝ) :
    2 * (f : ℝ) * log (2 * (q * (d * q)) : ℕ) + ((q : ℝ) * q) * H ≤
      (2 * g * (2 * d + 2) + H) * (q : ℝ)^2 := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog : log (2 * (q * (d * q)) : ℕ) ≤ (2 * (d : ℝ) + 2) * q := by
    rw [show ((2 * (q * (d * q)) : ℕ) : ℝ) = (2 * d) * (q : ℝ)^2 by push_cast; ring,
      log_mul (by positivity) (by positivity),log_pow]
    push_cast
    nlinarith [log_le_sub_one_of_pos (by positivity : 0 < 2 * (d : ℝ)),
      log_le_sub_one_of_pos (by positivity : 0 < (q : ℝ))]
  have hf' : (f : ℝ) ≤ g * (q : ℝ) := by exact_mod_cast hf
  calc
    _ ≤ 2 * (f : ℝ) * ((2 * (d : ℝ) + 2) * q) + ((q : ℝ) * q) * H := by gcongr
    _ ≤ 2 * (g * (q : ℝ)) * ((2 * (d : ℝ) + 2) * q) + ((q : ℝ) * q) * H := by gcongr
    _ = _ := by ring

end Colmez.Vacuum
