import ColmezArithmetic.Symbol
import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
# Finite terms from the absolute norms of fractional denominator ideals

Multiplying a vector by x divides its denominator module by x.
The normalized negative logarithm of the resulting fractional norm
therefore gains the normalized logarithm of the norm of x.
-/
noncomputable section
open NumberField Module
open scoped Classical nonZeroDivisors
namespace Colmez.Measured
variable {L : Type} [Field L] [NumberField L]

def rescaled (x : Lˣ) (I : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L :=
  FractionalIdeal.spanSingleton (𝓞 L)⁰ (x : L)⁻¹ * (I : FractionalIdeal (𝓞 L)⁰ L)

theorem mem_rescaled (x : Lˣ) (I : Ideal (𝓞 L)) (z : L) :
    z ∈ rescaled x I ↔ z * (x : L) ∈ (I : FractionalIdeal (𝓞 L)⁰ L) := by
  rw [rescaled,FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [mul_comm,← mul_assoc,mul_inv_cancel₀ x.ne_zero,one_mul]
  · exact fun h => ⟨_,h,by rw [mul_comm z,inv_mul_cancel_left₀ x.ne_zero]⟩

def valuation (I : FractionalIdeal (𝓞 L)⁰ L) : ℝ :=
  -Real.log (FractionalIdeal.absNorm I : ℝ) / finrank ℚ L

theorem elementLog_inv (x : Lˣ) : elementLog x⁻¹ = -elementLog x := by
  unfold elementLog
  rw [Units.val_inv_eq_inv_val,Algebra.norm_inv,Rat.cast_inv,abs_inv,Real.log_inv,neg_div]

theorem valuation_rescaled (x : Lˣ) {I : Ideal (𝓞 L)} (hi : I ≠ 0) :
    valuation (rescaled x I) = elementLog x - idealLog I := by
  have hn := mt Ideal.absNorm_eq_zero_iff.mp hi
  have hx : (Algebra.norm ℚ (x : L) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (mt Algebra.norm_eq_zero_iff.mp x.ne_zero)
  unfold valuation rescaled elementLog idealLog
  rw [map_mul,FractionalIdeal.coeIdeal_absNorm,FractionalIdeal.absNorm_span_singleton,
    Algebra.norm_inv,Rat.cast_mul,Rat.cast_abs,Rat.cast_inv,Rat.cast_natCast,abs_inv,
    Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hx)) (Nat.cast_ne_zero.mpr hn),Real.log_inv]
  ring

end Colmez.Measured
