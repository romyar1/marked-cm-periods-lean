import ColmezArithmetic.SeparationRefineDouble
import ColmezArithmetic.SeparationVacuumTate

/-!
# The graph comparison is invariant under the Tate change

The graph class depends only on the trace-one element modulo two.
The proof uses the parallelogram law and the Rosati adjoint. The
congruence of the multiplier modulo four supplies exactly this change.
-/
noncomputable section
open New New.Variety New.WeilData NumberField CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
namespace Colmez.Vacuum.Refinement
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {O : Type} [CommRing O]
    [StarRing O] [ModuleObj O A] {T : Over S} (x : T ⟶ A) (a d : O)
    {c : Pic A.left}

theorem pairing_shift (hc : c.ParallelogramLaw) (hd : star d = -d)
    (hr : c.pairing (d • x) x = c.pairing x (star d • x)) :
    c.pairing ((a + (d+d)) • x) x = c.pairing (a • x) x := by
  have h := hc.pairing_add_add_pairing_sub (a • x + d • x) (d • x) x
  rw [add_assoc,add_sub_cancel_right,twice_add x hc] at h
  have h₀ := hc.pairing_add_add_pairing_sub 0 (d • x) x
  have hz : c.pairing 0 x = 0 := by simp [Pic.pairing]
  rw [zero_add,zero_sub,hz,smul_zero] at h₀
  rw [hd,neg_smul,pairing_comm x] at hr
  rw [add_smul,add_smul]
  linear_combination (norm := module) h + h₀ + hr

theorem ratio_shift {I : Type} (L : LineBundle A.left I)
    (hc : L.picClass.ParallelogramLaw) (hd : star d = -d)
    (hr : L.picClass.pairing (d • 𝟙 A) (𝟙 A) = L.picClass.pairing (𝟙 A) (star d • 𝟙 A)) :
    (ratio L (a + (d+d))).picClass = (ratio L a).picClass := by
  rw [ratio_class,ratio_class]
  have he := pairing_shift _ a d hc hd hr
  rw [pairing_comm _ (𝟙 A),pairing_comm (a • 𝟙 A) (𝟙 A)] at he
  unfold Pic.pairing at he
  unfold gap
  linear_combination (norm := module) he

variable (E : Type) [Field E] [CMType E] [W : WeilData E]

def characteristic : 𝓞 E := ⟨traceOne, W.isIntegral_traceOne⟩

theorem characteristic_trace : characteristic E + star (characteristic E) = 1 := by
  apply RingOfIntegers.ext
  change (traceOne : E) + star (traceOne : E) = 1
  simp [traceOne,← add_div]

variable {E} {ρ : ℂ ≃+* ℂ} (T : Tate E ρ) (u : UnitCertificate E)

theorem tate_shift :
    let _ := T.weil u
    ∃ d : 𝓞 E, star d = -d ∧
      (show 𝓞 E from characteristic (Fibre E ρ)) = characteristic E + (d+d) := by
  let _ := T.weil u
  let d := (characteristic E + characteristic E - 1) * T.d
  have hval : (d : E) = - W.j⁻¹ * (T.d : E) := by
    change ((1-W.j⁻¹)/2 + (1-W.j⁻¹)/2 - 1) * (T.d : E) = _
    ring
  have hreal : star (T.d : E) = (T.d : E) := by
    have h := congrArg star T.congruent
    rw [star_sub,T.real,star_one,star_mul',star_ofNat] at h
    exact mul_left_cancel₀ (by norm_num : (4 : E) ≠ 0) (h.symm.trans T.congruent)
  refine ⟨d,?_,?_⟩
  · apply RingOfIntegers.ext
    change star (d : E) = -(d : E)
    rw [hval,star_mul',star_neg,star_inv₀,W.star_j,hreal,inv_neg,neg_neg,neg_mul,neg_neg]
  · apply RingOfIntegers.ext
    change (1-(W.j / T.t)⁻¹)/2 = (1-W.j⁻¹)/2 + ((d : E)+(d : E))
    rw [hval,inv_div,div_eq_mul_inv T.t]
    linear_combination -W.j⁻¹ / 2 * T.congruent

end Colmez.Vacuum.Refinement
