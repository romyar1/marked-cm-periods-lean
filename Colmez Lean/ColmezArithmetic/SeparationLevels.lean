import New.Reduction.Zeros.SplitPrimeWindows

/-!
# The uniform split-prime theorem for the three levels

The modulus and both endpoints may vary. The constant depends only
on the fixed normal closure. The conclusion is written out here to
keep the analytic theorem independent of the stage construction.
-/
noncomputable section
open New NumberField
namespace Colmez.Scales

theorem splitWindow (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] {U W : ℝ}, 1 ≤ U →
      c * (Real.log (n * U) + 1) ^ 2 ≤ W → W ≤ U →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD n] ∧ SplitsCompletely K p ∧ Real.log p ∈ Set.Icc U (U + W) :=
  New.exists_split_prime_modEq_one_log_mem_explicit K

end Colmez.Scales
