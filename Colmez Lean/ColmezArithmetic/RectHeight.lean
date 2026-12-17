import ColmezArithmetic.StageBaseChart
import Lib.CM.Colmez.DegreeBaseChange

/-!
# The degree in one coordinate is unchanged by extension

Only the formula for the mean of a function pulled back along restriction
of complex embeddings is needed here.
-/
noncomputable section
open NumberField Module New.Arakelov
namespace Colmez.HodgeChart
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
    (C D : HodgeChart K n) (T : Type) [Field T] [NumberField T] [Algebra K T]

theorem extend_part (i : Fin n) :
    (C.extend T).part (D.extend T) i = C.part D i := by
  let f := fun σ : K →+* ℂ => Real.log ‖C.t σ i‖ + Real.log ‖D.t σ i‖
  change (∑ σ : T →+* ℂ, f (σ.comp (algebraMap K T))) / (2 * finrank ℚ T) =
    (∑ σ : K →+* ℂ, f σ) / (2 * finrank ℚ K)
  have hn : (finrank K T : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := K) (M := T)).ne'
  rw [sum_comp_algebraMap,← finrank_mul_finrank ℚ K T,Nat.cast_mul]
  field_simp

end Colmez.HodgeChart
