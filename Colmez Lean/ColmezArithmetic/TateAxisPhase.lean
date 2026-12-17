import ColmezArithmetic.SeparationIntegralAxes

/-!
# The change of archimedean coordinates under rational rescaling

Dividing the polarizer by the CM norm of q exactly compensates
the absolute value of multiplication by q on the rational periods.
Only a complex phase remains on each axis.
-/
noncomputable section
open New New.WeilData NumberField
open scoped Classical ComplexConjugate
namespace Colmez.Vacuum
variable {E : Type} [Field E] [CMType E]

def infinityScale (W : WeilData E) (w : InfinitePlace E) : ℂ :=
  letI := W
  (scaleIdele E : 𝔸 E).1 w

theorem infinityScale_ne (W : WeilData E) (w : InfinitePlace E) :
    infinityScale W w ≠ 0 := by
  let := W
  exact scaleIdele_fst_ne_zero w

theorem infinityScale_sq (W : WeilData E) (w : InfinitePlace E) :
    Complex.normSq (infinityScale W w) = (2 * Real.pi * (Φ w W.j).im)⁻¹ := by
  let := W
  refine eq_inv_of_mul_eq_one_left (Complex.ofReal_injective ?_)
  simpa [infinityScale,Complex.normSq_eq_conj_mul_self] using conj_scaleIdele_mul E w

def axisPhase (V W : WeilData E) (q : E) (w : InfinitePlace E) : ℂ :=
  infinityScale V w / (Φ w q * infinityScale W w)

theorem norm_axisPhase (V W : WeilData E) {q : E} (hq : q ≠ 0)
    (h : V.j * (q * star q) = W.j) (w : InfinitePlace E) :
    ‖axisPhase V W q w‖ = 1 := by
  have hn := Complex.normSq_pos.mpr ((map_ne_zero (Φ w)).mpr hq)
  have hp := V.im_pos w
  have hi : (Φ w W.j).im = (Φ w V.j).im * Complex.normSq (Φ w q) := by
    rw [← h,map_mul,map_mul,map_star_complex,Complex.star_def,Complex.mul_conj]
    simp
  have hs : Complex.normSq (axisPhase V W q w) = 1 := by
    rw [axisPhase,map_div₀,map_mul,infinityScale_sq,infinityScale_sq,hi]
    have hpi := Real.pi_pos
    field_simp
  rw [Complex.normSq_eq_norm_sq] at hs
  nlinarith [norm_nonneg (axisPhase V W q w)]

def rationalImage (W : WeilData E) (u : Unit → E) : TorusSpace E :=
  letI := W
  realImage u

theorem rationalImage_rescale (V W : WeilData E) (q : E) (u : Unit → E)
    (i : InfinitePlace E × Unit) :
    rationalImage W (q⁻¹ • u) i = axisPhase V W q i.1 * rationalImage V u i := by
  have h (D : WeilData E) (v : Unit → E) :
      rationalImage D v i = Φ i.1 (v i.2) / infinityScale D i.1 := by
    let := D
    exact realImage_apply _ _
  rw [h,h,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,axisPhase]
  have hs := infinityScale_ne V i.1
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  calc
    _ = (infinityScale V i.1 * (infinityScale V i.1)⁻¹) *
        ((Φ i.1 q)⁻¹ * Φ i.1 (u i.2) * (infinityScale W i.1)⁻¹) := by
      rw [mul_inv_cancel₀ hs,one_mul]
    _ = _ := by ring

end Colmez.Vacuum
