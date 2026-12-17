import ColmezArithmetic.BettiComparison

/-!
# Reversing the two classes in the complex comparison

Each period is now evaluated on the same rational Betti generator,
including the reciprocal class supported on the other half of the labels.
The Tate term is recovered by adding the two orders of the ratio.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez.CMModel.Betti.Comparison
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} {A : CMModel η S} {b : A.Betti}
    (C : b.Comparison) (i : Fin A.n) (x y : A.Lˣ)

def inverseRatio : ℝ :=
  (∑ σ : A.L →+* ℂ, Real.log ‖(2 * (π : ℂ) * Complex.I) *
    (C.oppositePeriod σ i / σ (y : A.L)) /
      (σ (x : A.L) * generatorPeriod ((C.maps σ).first (Pi.single (A.τ i) (σ (C.m i)))))‖) /
    finrank ℚ A.L

theorem inverseRatio_eq : C.inverseRatio i x y = b.reverseRatio i x y := by
  simp only [inverseRatio,reverseRatio,C.first,norm_div,norm_mul,C.opposite_norm,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,mul_one,Complex.norm_ofNat]

theorem tate_log : C.periodRatio i x y + C.inverseRatio i x y = 2 * Real.log (2 * π) := by
  rw [C.periodRatio_eq,C.inverseRatio_eq,b.ratio_add_reverse]

end Colmez.CMModel.Betti.Comparison
