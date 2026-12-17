import Lib.Weil.Construction.ThetaDictionary
import Lib.Adelic.Adeles.StrongApproximation

/-!
# Exact trace formula for the Fock alternating form
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open New New.Space NumberField Complex
open scoped Classical

private theorem fock_scalar (x y j z : ℂ) (hj : j.re = 0)
    (hz : star z * z * (2 * Real.pi * j.im) = 1) :
    ((star (x / z) * (y / z)).im - (star (y / z) * (x / z)).im) / (2 * Real.pi) =
      2 * (j * star y * x).re := by
  have cancel (a b : ℂ) : star (a / z) * (b / z) = star a * b * (2 * Real.pi * j.im) := by
    rw [star_div₀, div_mul_div_comm, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hz]
  rw [cancel, cancel]
  simp only [mul_im,mul_re,Complex.star_def,conj_im,conj_re,ofReal_re,ofReal_im,hj,
    re_ofNat,im_ofNat]
  field_simp
  ring

/-- Exact trace of the alternating form in rank one, including the factor of two. -/
theorem fock_trace {E : Type} [Field E] [CMType E] [W : WeilData E] (a b : Unit → E) :
    (fockForm (InfinitePlace E × Unit)).riemannForm (realImage a) (realImage b) =
      (Algebra.trace ℚ E (W.j * star (b ()) * a ()) : ℝ) := by
  simp only [riemannForm_def,fockForm_apply,dotProduct,Pi.star_apply,Fintype.sum_prod_type,
    Fintype.sum_unique,sub_im,im_sum,← Finset.sum_sub_distrib,Finset.sum_div,
    trace_eq_sum_Φ,map_mul,map_star_complex,realImage_apply]
  apply Finset.sum_congr rfl
  intro w _
  apply fock_scalar _ _ _ _ _ (WeilData.conj_scaleIdele_mul E w)
  have hh := congrArg Complex.re (map_star_complex (Φ w) W.j)
  rw [W.star_j,map_neg,neg_re,Complex.star_def,conj_re] at hh
  linarith

end Colmez.Vacuum.IdealPeriods
