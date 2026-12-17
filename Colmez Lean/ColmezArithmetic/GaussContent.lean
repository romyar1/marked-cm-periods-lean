import Lib.CM.Colmez.TypeLatticeEigenline
import Mathlib.RingTheory.DedekindDomain.GaussLemma

/-! Gauss content over Dedekind domains. Packaging a finite family of
integral generators as coefficients lets one treat all their conjugate
differences together, with no restriction on the residue characteristic. -/
noncomputable section
open Polynomial IsDedekindDomain New.Colmez
open scoped Pointwise Classical NNReal
namespace Colmez

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem content_mul (f g : R[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  refine le_antisymm (contentIdeal_mul_le_mul_contentIdeal f g) ?_
  by_cases h : f * g = 0
  · rcases mul_eq_zero.mp h with rfl | rfl <;> simp
  have hI := mt (contentIdeal_eq_bot_iff (p := f * g)).mp h
  rw [contentIdeal_def f, contentIdeal_def g, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp ha
  obtain ⟨j, _, rfl⟩ := mem_coeffs_iff.mp hb
  refine mem_of_forall_emultiplicity_le hI fun P hP hP0 => ?_
  let v : HeightOneSpectrum R := ⟨P, hP, hP0⟩
  have hb : (1 : ℝ≥0) < 2 := by norm_num
  let A := v.intAdicAbv hb
  obtain ⟨k, hk⟩ := exists_eq_gaussNorm A 1 (f * g)
  have hab (p : R[X]) (n : ℕ) : A (p.coeff n) ≤ p.gaussNorm A 1 := by
    simpa only [one_pow, mul_one] using le_gaussNorm A p zero_le_one n
  have hle : A (f.coeff i * g.coeff j) ≤ A ((f * g).coeff k) := by
    rw [map_mul, ← mul_one (A ((f * g).coeff k)), ← one_pow k, ← hk,
      gaussNorm_mul (v.isNonarchimedean_intAdicAbv hb) one_pos]
    exact mul_le_mul (hab f i) (hab g j) (A.nonneg _) ((A.nonneg _).trans (hab f i))
  have hval : v.intValuation (f.coeff i * g.coeff j) ≤ v.intValuation ((f * g).coeff k) :=
    (WithZeroMulInt.toNNReal_strictMono hb).le_iff_le.mp (NNReal.coe_le_coe.mp hle)
  have hf := Ideal.finiteMultiplicity hP.ne_top hI
  rw [hf.emultiplicity_eq_multiplicity]
  apply v.intValuation_le_exp_iff_le_emultiplicity.mp
  apply hval.trans
  rw [v.intValuation_le_pow_iff_mem]
  exact Ideal.le_of_dvd (pow_multiplicity_dvd P (f * g).contentIdeal)
    ((f * g).coeff_mem_contentIdeal k)

theorem content_prod {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).contentIdeal = ∏ i ∈ s, (f i).contentIdeal := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, content_mul, ih, Finset.prod_insert hi]

end Colmez
