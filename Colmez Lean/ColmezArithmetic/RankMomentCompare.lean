import ColmezArithmetic.RankMomentRoom

/-!
# Combining the logarithmic estimates for the moment ratio

Keep the factorials in the degree and mass estimates until the
two are subtracted. The term at k−1 then adds to the logarithm
of the dimension. The error from the unipotent exponent is bounded
before using the terminal interval.
-/
noncomputable section
open New Real
namespace Colmez.RankFilling

theorem log_pred {N : ℝ} {k : ℕ} (hN : 2 ≤ N) (hk : 0 < k) :
    (k : ℝ) * log N - 1 ≤ log (N ^ k - 1) ∧ log (N ^ k - 1) ≤ (k : ℝ) * log N := by
  have hn : 2 ≤ N ^ k := hN.trans (le_self_pow₀ (by linarith) hk.ne')
  have hp : 0 < N ^ k - 1 := by linarith
  have h₁ := log_le_log (by linarith : 0 < N ^ k) (by linarith : N ^ k ≤ 2 * (N ^ k - 1))
  have h₂ := log_le_log hp (by linarith : N ^ k - 1 ≤ N ^ k)
  rw [log_mul (by norm_num) hp.ne', log_pow] at h₁
  rw [log_pow] at h₂
  exact ⟨by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],h₂⟩

set_option maxHeartbeats 800000 in
theorem compare_logs {f k m u L M N t d c j g z D P F : ℝ}
    (hf : 1 ≤ f) (hk : 1 ≤ k) (hu : 0 ≤ u) (hm : 2 * u + 2 = m)
    (hL : 256 ≤ L) (hsmall : 1000 * m^2 ≤ k)
    (hM : M ∈ Set.Icc (20*L) (22*L))
    (hN : N ∈ Set.Icc (m*t + (m-1)*(M+d-c) - 15/2*L)
      (m*t + (m-1)*(M+d-c) - 15/2*L + L/16))
    (hj : k * N - 1 ≤ j ∧ j ≤ k * N)
    (hg : |g - f * ((m-1)*k*(d-c) + F)| ≤ 4 * f * m^2 * L)
    (hD : |D + f * (P + F) - f * m * k * t| ≤ f * (2 * m^2 * L + 2 * k))
    (hz : z + f * P ∈ Set.Icc 0 (f * k * (5/4 * L))) :
    f * k * (11 * L) ≤ z + f * j - g - D - f * (u * (2*k + 2*u + 1)) * M ∧
    z + f * j - g - D - f * (u * (2*k + 2*u + 1)) * M ≤ f * k * (M - 6 * L) := by
  have hf₀ : 0 ≤ f := by linarith
  have hk₀ : 0 ≤ k := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hfk := mul_nonneg hf₀ hk₀
  have hm' : u * (2*u+1) ≤ m^2 := by rw [← hm]; nlinarith
  have hM₀ : 0 ≤ M := by linarith [hM.1]
  have h₁ := mul_le_mul_of_nonneg_left hN.1 hfk
  have h₂ := mul_le_mul_of_nonneg_left hN.2 hfk
  have h₃ := mul_le_mul_of_nonneg_left hj.1 hf₀
  have h₄ := mul_le_mul_of_nonneg_left hj.2 hf₀
  have h₅ := mul_le_mul_of_nonneg_left hM.1 hfk
  have h₆ := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hf₀ hL₀)
  have h₇ := mul_le_mul_of_nonneg_left hL hfk
  have h₈ := mul_le_mul_of_nonneg_left hk hf₀
  have h₉ := mul_le_mul_of_nonneg_left (mul_le_mul hm' hM.2 hM₀ (sq_nonneg m)) hf₀
  have h₁₀ : 0 ≤ f * (u * (2*u+1) * M) := by positivity
  have h₁₁ : f * (u * (2*k + 2*u + 1)) * M =
      f * k * (m-2) * M + f * (u * (2*u+1) * M) := by rw [← hm]; ring
  rw [abs_le] at hg hD
  rw [h₁₁]
  constructor
  · linarith only [h₁,h₃,h₅,h₆,h₇,h₈,h₉,hg.2,hD.2,hz.1,hfk]
  · linarith only [h₂,h₄,h₆,h₇,h₁₀,hg.1,hD.1,hz.2,hfk]

theorem ratio_window {R M b : ℝ} {k f : ℕ} (hR : 0 < R) (hM : 0 < M) (hb : 0 < b)
    (h : (f : ℝ) * k * (11 * log b) ≤ log R ∧ log R ≤ (f : ℝ) * k * (log M - 6 * log b)) :
    R ∈ Set.Icc (b ^ (11 * (k*f))) ((M / b^6) ^ (k*f)) := by
  constructor
  · apply (log_le_log_iff (by positivity) hR).mp
    rw [log_pow]
    push_cast
    linarith
  · apply (log_le_log_iff hR (by positivity)).mp
    rw [log_pow,log_div hM.ne' (by positivity),log_pow]
    push_cast
    linarith

end Colmez.RankFilling
