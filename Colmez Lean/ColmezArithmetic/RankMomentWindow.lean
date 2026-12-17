import ColmezArithmetic.RankMomentCompare

/-!
# The scalar moment window with exact powers

This converts the four logarithmic estimates to a two-sided
inequality for the quotient of the main term and the identity
contribution. The factorial at k−1 is retained.
-/

noncomputable section
open New Real Finset
namespace Colmez.RankFilling

set_option maxHeartbeats 800000 in
theorem moment_window {f k m u R : ℕ} {L M N b t d c z g G D : ℝ}
    (hf : 0 < f) (hk : 0 < k) (hkR : k ≤ R) (hm : 2 * u + 2 = m)
    (hL : 256 ≤ L) (hs : 1000 * m^2 ≤ k) (hlog : log b = L) (hb : 0 < b)
    (hM₀ : 0 < M) (hN₀ : 2 ≤ N) (hz₀ : 0 < z) (hg₀ : 0 < g) (hG₀ : 0 < G) (hD₀ : 0 < D)
    (hM : log M ∈ Set.Icc (20*L) (22*L))
    (hN : log N ∈ Set.Icc (m*t + ((m:ℝ)-1)*(log M+d-c) - 15/2*L)
      (m*t + ((m:ℝ)-1)*(log M+d-c) - 15/2*L + L/16))
    (hg : |log G - log g - f * (((m:ℝ)-1)*k*(d-c) +
      ∑ i ∈ Ico k R, log (i.factorial : ℝ))| ≤ 4 * f * (m:ℝ)^2 * L)
    (hD : |log D + f * (∑ i ∈ Ico (k-1) R, log (i.factorial : ℝ)) -
      f * (m:ℝ) * k * t| ≤ f * (2 * (m:ℝ)^2 * L + 2 * k))
    (hz : log z + f * log ((k-1).factorial : ℝ) ∈ Set.Icc 0 (f * (k:ℝ) * (5/4 * L))) :
    z * (N^k - 1)^f * g / (D * G * M^(f * (u * (2*k+2*u+1)))) ∈
      Set.Icc (b ^ (11 * (k*f))) ((M / b^6) ^ (k*f)) := by
  have hp : 0 < N ^ k - 1 := by
    have := le_self_pow₀ (by linarith : 1 ≤ N) hk.ne'
    linarith
  have hfac : (∑ i ∈ Ico (k-1) R, log (i.factorial : ℝ)) =
      log ((k-1).factorial : ℝ) + ∑ i ∈ Ico k R, log (i.factorial : ℝ) := by
    rw [← sum_Ico_consecutive _ (by omega : k-1 ≤ k) hkR, Nat.Ico_pred_singleton hk, sum_singleton]
  rw [hfac] at hD
  have h := compare_logs (by exact_mod_cast hf : (1:ℝ) ≤ f) (by exact_mod_cast hk : (1:ℝ) ≤ k)
    (Nat.cast_nonneg u) (by exact_mod_cast hm : 2 * (u:ℝ) + 2 = m) hL
    (by exact_mod_cast hs) hM hN (log_pred hN₀ hk) hg hD hz
  apply ratio_window (by positivity) hM₀ hb
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,hlog]
  push_cast
  constructor <;> linarith only [h.1,h.2]

end Colmez.RankFilling
