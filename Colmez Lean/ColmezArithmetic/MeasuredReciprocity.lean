import ColmezArithmetic.MeasuredValues

/-!
# The different in the sum of valuations of a dual pair

The two rescaled fractional denominators multiply to the integral
full axis, so their valuations add to the negative logarithmic
different contribution. This calculation applies on either chart.
-/
noncomputable section
open NumberField New.Colmez
open scoped Classical nonZeroDivisors
namespace Colmez.Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [Fintype ι] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)}
    (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (hτ : Function.Injective τ) (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG)

include hτ hfg in
theorem fractional_product (i : ι) (x : Lˣ) :
    rescaled x (cotangentIdeal τ φ M hM i) * rescaled x⁻¹ (reciprocalIdeal τ φ M i) =
      (((fullIdeal (τ i)).map (integralLabel φ)) : FractionalIdeal (𝓞 L)⁰ L) := by
  rw [rescaled,rescaled,Units.val_inv_eq_inv_val,inv_inv,mul_mul_mul_comm,
    ← map_mul,inv_mul_cancel₀ x.ne_zero,
    map_one,one_mul,← FractionalIdeal.coeIdeal_mul,
    tensor_denominators τ φ M hτ hM hfg]

include hτ hfg in
theorem valuation_pair (i : ι) (x : Lˣ) :
    valuation (rescaled x (cotangentIdeal τ φ M hM i)) +
      valuation (rescaled x⁻¹ (reciprocalIdeal τ φ M i)) = -idealLog (fullIdeal (τ i)) := by
  have hn := full_ne_zero φ (τ i)
  rw [← tensor_denominators τ φ M hτ hM hfg] at hn
  have h := left_ne_zero_of_mul hn
  have h' := right_ne_zero_of_mul hn
  rw [valuation_rescaled x h,valuation_rescaled x⁻¹ h',elementLog_inv,← idealLog_map φ,
    ← tensor_denominators τ φ M hτ hM hfg]
  unfold idealLog
  rw [map_mul,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h))
    (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h'))]
  ring

end Colmez.Measured
