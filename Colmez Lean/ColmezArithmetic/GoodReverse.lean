import ColmezArithmetic.GoodDiscard

/-!
# Adjunction in the transposed primitive direction
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries MatrixFactors MatrixCongruence Fixed

variable {p : ℕ} [Fact p.Prime] {F : MvPowerSeries Bool ℂ_[p]} {r s : ℕ}

/-- This applies to the transposed pair of labels using the conjugate
of the integer in Rosati adjunction. -/
theorem project_transpose (hr : 0 < r) (hc : r.Coprime s) (hf : F.constantCoeff = 1)
    (x y : ℂ_[p]) (he : Equivalent (rescale (pair y 1) F) (rescale (pair 1 x) F)) :
    Compared (integralSeries (valRingCp p))
      (PowerSeries.rescale (x ^ s) (project r s F))
      (PowerSeries.rescale (y ^ r) (project r s F)) := by
  have hh := project_comparison hr hc (by simp [hf]) he.symm
  simpa only [project_rescale r s hf,pair,Bool.false_eq_true,↓reduceIte,one_pow,
    one_mul,mul_one] using hh

end Colmez.Local.Good
