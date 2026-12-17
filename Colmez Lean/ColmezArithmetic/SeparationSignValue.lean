import ColmezArithmetic.SeparationRefineMultiplier

/-!
# The trace graph determines a lattice value

The Hermitian form evaluated on the trace-one diagonal has real part
equal to half the quadratic form. Its imaginary part gives the signed
Appell–Humbert characteristic.
-/
noncomputable section
open New New.Space New.ThetaTori New.WeilData NumberField
open scoped Classical ComplexConjugate Real
namespace Colmez.Vacuum.Refinement
open IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E] (a : 𝓞 E)

theorem exp_trace (ha : a + star a = 1) (ht : (a : E) = traceOne) (l : TorusSpace E) :
    Complex.exp (fockForm _ l (diagonal a l)) =
      signedFactor E l * Complex.exp (fockForm _ l l / 2) := by
  have h : (fockForm _).riemannForm l (diagonal a l) =
      (fockForm _).riemannForm (diagonal (star a) l) l := by
    rw [riemannForm_def,riemannForm_def,form_adjoint a,form_adjoint (star a),star_star]
  have hm : Complex.exp ((π : ℂ) * Complex.I * (fockForm _).riemannForm l (diagonal a l)) =
      signedFactor E l := by
    rw [h]
    unfold signedFactor canonicalMultiplier
    have hb : diagonal (star a) = (.pi fun i : InfinitePlace E × Unit =>
        conj (Φ i.1 (traceOne : E)) • ContinuousLinearMap.proj i :
          TorusSpace E →L[ℂ] TorusSpace E) := by
      ext z i
      rw [diagonal_apply,coe_star_ringOfIntegers,map_star_complex,ht]
      rfl
    rw [hb]
  have hsum := form_trace a ha l l
  simp only [map_add,_root_.add_apply] at hsum
  rw [← hm,← Complex.exp_add]
  congr 1
  linear_combination (hsum + signed_appell.sub_eq_riemannForm l (diagonal a l)) / 2

private theorem lattice_aux {x y z d c : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0)
    (hg : z * (c*c) * (x*x*y)⁻¹ = c * (c*c) * (c*c*c)⁻¹)
    (hs : z*c = d*x*y) : x = d*c := by
  rw [← mul_assoc c c c,mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hc hc) hc)] at hg
  rw [mul_inv_eq_one₀ (mul_ne_zero (mul_ne_zero hx hx) hy)] at hg
  apply mul_right_cancel₀ (mul_ne_zero hx hy)
  rw [show x * (x*y) = x*x*y by ring,← hg]
  linear_combination c * hs

theorem lattice_sign {x y z c : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0)
    (hg : z * (c*c) * (x*x*y)⁻¹ = c * (c*c) * (c*c*c)⁻¹)
    (ha : a + star a = 1) (ht : (a : E) = traceOne) (l : TorusSpace E)
    (hs : z*c = Complex.exp (fockForm _ l (diagonal a l))*x*y) :
    x = signedFactor E l * Complex.exp (fockForm _ l l / 2) * c := by
  rw [← exp_trace a ha ht]
  exact lattice_aux hx hy hc hg hs

end Colmez.Vacuum.Refinement
