import ColmezArithmetic.RankFillingError
import Lib.SiegelWeil.OneVector.SiegelClassSum

/-!
# The mass contribution to the marked moment ratio

Apply the one-vector estimate at each intervening rank. Isolate
the factorials that cancel the formal-degree denominators and
bound the variation of the rank on this short interval.
-/

noncomputable section
open New NumberField Finset Real
open scoped Classical
namespace Colmez.RankFilling

private theorem mass_step {k j m L f d c a z : ℝ} (hm : 1 ≤ m) (hf : 1 ≤ f)
    (hL : 1 ≤ L) (hk : k ≤ j) (hj : j + 1 ≤ k + m)
    (hd : |d| ≤ L) (hc : |c| ≤ L)
    (he : |z - f * ((j + 1/2) * d + a - (j + 1) * c)| ≤ 2) :
    |z - f * (k * (d - c) + a)| ≤ 4 * f * m * L := by
  have hp : 0 ≤ f := by linarith
  have h₁ : |(j + 1/2 - k) * d| ≤ m * L := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ j + 1/2 - k)]
    exact mul_le_mul (by linarith) hd (abs_nonneg _) (by linarith)
  have h₂ : |(j + 1 - k) * c| ≤ m * L := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ j + 1 - k)]
    exact mul_le_mul (by linarith) hc (abs_nonneg _) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) hp
  rw [← abs_of_nonneg hp, ← abs_mul, abs_of_nonneg hp] at h₃
  have h₄ : 1 ≤ f * m * L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hf hm) hL
  rw [abs_le] at he h₃ ⊢
  constructor <;> linarith

theorem mass_log {E : Type} [Field E] [CMType E] [WeilData E]
    (S : Shape) (L : ℝ) (hL : 1 ≤ L) (hr : |log (rootDiscr E)| ≤ L)
    (hπ : |log (2*π)| ≤ L) (hk : 4 * S.ϱ + 12 ≤ S.k)
    (hf : 8 * Core.numInfPlaces E ≤ 2 ^ S.ϱ) {m : ℕ}
    (hm : 2 * S.ϱ + 2 = m) (he : S.k - 1 + m = S.r) :
    |log (mass E S.r) - log (mass E S.k) -
      Core.numInfPlaces E * (((m : ℝ) - 1) * S.k *
        (log (rootDiscr E) - log (2*π)) + ∑ j ∈ Ico S.k S.r, log (j.factorial : ℝ))| ≤
        4 * Core.numInfPlaces E * (m : ℝ)^2 * L := by
  let f : ℝ := Core.numInfPlaces E
  have hf₀ : 1 ≤ f := by
    change (1 : ℝ) ≤ Fintype.card (InfinitePlace E)
    exact_mod_cast Fintype.card_pos
  have hm₀ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hkr : S.k ≤ S.r := by omega
  let F (j : ℕ) := log (mass E j)
  let G (j : ℕ) := f * (S.k * (log (rootDiscr E) - log (2 * π)) + log (j.factorial : ℝ))
  have hstep (j : ℕ) (hj : j ∈ Ico S.k S.r) :
      |(F (j+1) - F j) - G j| ≤ 4 * f * m * L := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    have h₃ := abs_log_mass_ratio_sub_le E j S.ϱ hf (by omega)
    apply mass_step hm₀ hf₀ hL (Nat.cast_le.mpr h₁) _ hr hπ
    · exact h₃.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    · exact_mod_cast (show j + 1 ≤ S.k + m by omega)
  have hc : ((Ico S.k S.r).card : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.card_Ico, show S.r - S.k = m - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hstep)
  rw [sum_sub_distrib, sum_Ico_sub F hkr, sum_const, nsmul_eq_mul, hc] at ht
  simp only [G, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hc] at ht
  change |F S.r - F S.k - f * _| ≤ 4 * f * (m : ℝ)^2 * L
  have h₀ : 0 ≤ f * m * L := by positivity
  rw [abs_le] at ht ⊢
  constructor <;> linarith

end Colmez.RankFilling
