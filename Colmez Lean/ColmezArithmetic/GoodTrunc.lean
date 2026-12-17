import ColmezArithmetic.GoodResidue
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Polynomial evaluation at nilpotent jet arguments

When a jet x vanishes at the origin, the full formal power series
F(xT) is a polynomial in T of degree at most H. Evaluation at one
is then the finite sum used in the matrix congruence.
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixCongruence PowerSeries

variable {K J : Type} [Field K] [CommRing J] {x : J} {H : ℕ}

def argPoly (H : ℕ) (φ : K →+* J) (F : PowerSeries K) (x : J) : Polynomial J :=
  trunc (H + 1) (rescale x (F.map φ))

theorem coe_argPoly (φ : K →+* J) (F : PowerSeries K) (hx : x ^ (H + 1) = 0) :
    (argPoly H φ F x : PowerSeries J) = rescale x (F.map φ) := by
  ext n
  rw [argPoly,Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  · rename_i hn
    rw [coeff_rescale,pow_eq_zero_of_le (not_lt.mp hn) hx,zero_mul]

theorem eval_argPoly (φ : K →+* J) (F : PowerSeries K) (H : ℕ) (x : J) :
    (argPoly H φ F x).eval 1 = evaluate H (fun n => φ (coeff n F)) x := by
  rw [argPoly, Polynomial.eval, eval₂_trunc_eq_sum_range, evaluate]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [RingHom.id_apply, one_pow, mul_one, coeff_rescale, coeff_map, mul_comm]

theorem cancel_argPoly (φ : K →+* J) (F : PowerSeries K) (h0 : coeff 0 F = 1)
    (hx : x ^ (H + 1) = 0) : argPoly H φ F⁻¹ x * argPoly H φ F x = 1 := by
  apply Polynomial.coe_injective
  rw [Polynomial.coe_mul,coe_argPoly _ _ hx,coe_argPoly _ _ hx,← map_mul,← map_mul,
    PowerSeries.inv_mul_cancel _ (by rw [← coeff_zero_eq_constantCoeff,h0]; exact one_ne_zero),
    map_one,map_one,Polynomial.coe_one]

theorem eval_one_mem (S : Subring J) (P : Polynomial J)
    (hp : ∀ n, coeff n (P : PowerSeries J) ∈ S) : P.eval 1 ∈ S := by
  rw [Polynomial.eval_eq_sum_range]
  apply S.sum_mem
  intro i _
  rw [one_pow,mul_one,← Polynomial.coeff_coe]
  exact hp i

theorem jet_pow_zero {σ : Type} [Finite σ] {O : Subring K} {x : Jet σ K H}
    (hx : x ∈ integralJets σ O H) (hn : x ∈ nilradical (Jet σ K H)) : x ^ (H + 1) = 0 := by
  obtain ⟨g,rfl⟩ := hx
  let f := MvPowerSeries.map O.subtype g
  change MatrixCongruence.jet H f ∈ nilradical _ at hn
  change (MatrixCongruence.jet H f) ^ (H + 1) = 0
  obtain ⟨m,hm⟩ := mem_nilradical.mp hn
  rw [← map_pow,← map_zero (MatrixCongruence.jet H),jet_eq_iff] at hm
  have he := hm 0 (by simp)
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_pow,map_zero] at he
  have hf := eq_zero_of_pow_eq_zero he
  rw [← map_pow,← map_zero (MatrixCongruence.jet H),jet_eq_iff]
  intro d hd
  rw [map_zero]
  exact MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by simp [hf]) (by omega)

end Colmez.Local.Good
