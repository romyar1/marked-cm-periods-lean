import ColmezArithmetic.GoodNormal
import ColmezArithmetic.GoodSpan

/-!
# Formal endomorphisms commuting with doubling are linear in exponential coordinates
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Tate.FormalInverse

variable {I K : Type} [Field K] [CharZero K]

theorem double_rigid {F G : MvPowerSeries I K}
    (h₀ : F.constantCoeff = G.constantCoeff)
    (h₁ : ∀ i, coeff (Finsupp.single i 1) F = coeff (Finsupp.single i 1) G)
    (hF : rescale (fun _ => (2 : K)) F = C 2 * F)
    (hG : rescale (fun _ => (2 : K)) G = C 2 * G) : F = G := by
  ext d
  by_cases hd : d.degree ≤ 1
  · by_cases hz : d = 0
    · simpa [hz,coeff_zero_eq_constantCoeff_apply] using h₀
    obtain ⟨i,rfl⟩ := single_if_small hd hz
    exact h₁ i
  have h2 : (2 : K) ^ d.degree ≠ 2 := by
    have h : (2 : ℕ) ^ d.degree ≠ 2 := by
      simpa using (Nat.pow_lt_pow_right (by decide : 1 < 2) (lt_of_not_ge hd)).ne'
    exact_mod_cast h
  have hz {A : MvPowerSeries I K} (ha : rescale (fun _ => (2 : K)) A = C 2 * A) :
      coeff d A = 0 := by
    have he := congrArg (coeff d) ha
    rw [coeff_rescale,coeff_C_mul] at he
    simp only [Finsupp.prod,Finset.prod_pow_eq_pow_sum] at he
    exact by_contra fun hn => h2 (mul_right_cancel₀ hn he)
  rw [hz hF,hz hG]

end Colmez.Local.Good
