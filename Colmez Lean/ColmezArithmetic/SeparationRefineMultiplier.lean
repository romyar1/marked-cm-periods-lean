import ColmezArithmetic.SeparationIntegralDensity
import ColmezArithmetic.SeparationVacuumEndomorphism

/-!
# The trace-one characteristic of the analytic frame

The cross terms of the Fock form sum to one copy of the original
form. The semicharacter contributes the other copy of the signed
multiplier because its argument is precisely the adjoint of the
trace-one action. Both identities hold before squaring.
-/
noncomputable section
open New New.Space New.Variety New.ThetaTori New.WeilData NumberField
open scoped Classical ComplexConjugate Real
namespace Colmez.Vacuum.Refinement
open IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] (a : 𝓞 E)

theorem form_adjoint (x y : TorusSpace E) :
    fockForm _ (diagonal a x) y = fockForm _ x (diagonal (star a) y) := by
  rw [fockForm_apply,fockForm_apply,dotProduct,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply,diagonal_apply,star_mul',coe_star_ringOfIntegers,map_star_complex]
  ring

theorem form_trace (ha : a + star a = 1) (x y : TorusSpace E) :
    fockForm _ (x + diagonal a x) (y + diagonal a y) =
      fockForm _ x y + fockForm _ x y + fockForm _ (diagonal a x) (diagonal a y) := by
  have hs : diagonal (star a) y + diagonal a y = y := by
    funext i
    rw [Pi.add_apply,diagonal_apply,diagonal_apply,← add_mul,← map_add]
    have he : ((star a : 𝓞 E) : E) + (a : E) = 1 := by
      rw [add_comm]
      exact congrArg (fun u : 𝓞 E => (u : E)) ha
    rw [he,map_one,one_mul]
  have hx := congrArg (fockForm _ x) hs
  rw [map_add] at hx
  simp only [map_add,_root_.add_apply,form_adjoint a x y]
  linear_combination hx

variable [WeilData E]

theorem signed_appell : IsAppellHumbert (L := realLattice E Unit) (fockForm _) (signedFactor E) := by
  let b : TorusSpace E →L[ℂ] TorusSpace E := .pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : TorusSpace E) (x : InfinitePlace E × Unit) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  exact isAppellHumbert_realLattice hb

theorem signed_trace (ht : (a : E) = traceOne) (l : TorusSpace E) (hl : l ∈ realLattice E Unit) :
    signedFactor E (l + diagonal a l) =
      signedFactor E l * signedFactor E l * signedFactor E (diagonal a l) := by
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
  rw [add_comm,(signed_appell (E := E)).semicharacter _ (diagonal_lattice a hl) _ hl,hm]
  ring

def factor (l z : TorusSpace E) :=
  signedFactor E l * Complex.exp (fockForm _ l z + fockForm _ l l / 2)

theorem factor_ne {l : TorusSpace E} (hl : l ∈ realLattice E Unit) (z : TorusSpace E) :
    factor l z ≠ 0 := mul_ne_zero (signed_appell.ne_zero hl) (Complex.exp_ne_zero _)

theorem factor_trace (ha : a + star a = 1) (ht : (a : E) = traceOne)
    {l : TorusSpace E} (hl : l ∈ realLattice E Unit) (z : TorusSpace E) :
    factor (l + diagonal a l) (z + diagonal a z) =
      factor l z * factor l z * factor (diagonal a l) (diagonal a z) := by
  unfold factor
  rw [signed_trace a ht l hl,form_trace a ha,form_trace a ha]
  have h (x y z t : ℂ) : x + x + y + (z + z + t) / 2 =
      (x + z / 2) + (x + z / 2) + (y + t / 2) := by ring
  rw [h,Complex.exp_add,Complex.exp_add]
  ring

end Colmez.Vacuum.Refinement
