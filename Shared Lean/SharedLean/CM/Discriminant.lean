import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The relative different and logarithmic root discriminants in a tower. -/

open NumberField Module
namespace SharedLean.CM
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

theorem discr_abs_pos : 0 < ((discr K).natAbs : ℝ) := by
  exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)

theorem rootDiscr_pos : 0 < rootDiscr K := by
  rw [rootDiscr_def, ← Nat.cast_natAbs]
  exact Real.rpow_pos_of_pos (discr_abs_pos K) _

theorem log_rootDiscr :
    Real.log (rootDiscr K) = Real.log ((discr K).natAbs : ℝ) / finrank ℚ K := by
  rw [rootDiscr_def, ← Nat.cast_natAbs, Real.log_rpow (discr_abs_pos K), div_eq_inv_mul]

variable [Algebra K L]

/-- The discriminant equality in Corollary 2.3, without a normality,
CM, or tameness assumption. -/
theorem log_rootDiscr_ratio :
    Real.log (rootDiscr L / rootDiscr K) =
      Real.log ((differentIdeal (𝓞 K) (𝓞 L)).absNorm : ℝ) / finrank ℚ L := by
  have ht := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have hp : 0 < ((differentIdeal (𝓞 K) (𝓞 L)).absNorm : ℝ) := by
    have h := discr_abs_pos L
    rw [ht, Nat.cast_mul] at h
    exact pos_of_mul_pos_left h (by positivity)
  rw [Real.log_div (rootDiscr_pos L).ne' (rootDiscr_pos K).ne',
    log_rootDiscr, log_rootDiscr, ht, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul hp.ne' (pow_pos (discr_abs_pos K) _).ne', Real.log_pow,
    ← finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have ha : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hb : (0 : ℝ) < finrank K L := by exact_mod_cast finrank_pos
  field_simp
  ring

end SharedLean.CM
