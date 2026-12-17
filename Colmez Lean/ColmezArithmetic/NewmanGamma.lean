import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# The odd archimedean factors in §2

Deligne's duplication identity combines the logarithmic derivatives of
the two real gamma factors into the logarithmic derivative of the complex
factor at one. In particular, the exponent of π and the factor of 2 are
both accounted for.
-/

noncomputable section
open Filter Topology
open scoped Real
namespace Colmez

/-- The gamma factor of a single odd real character. -/
def oddGamma (s : ℂ) : ℂ := Complex.Gammaℝ (s + 1)

private theorem gammaReal_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hd := (Complex.differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  change DifferentiableAt ℂ (fun z => (Complex.Gammaℝ z)⁻¹⁻¹) s at hd
  simpa only [inv_inv] using hd

theorem oddGamma_diff {s : ℂ} (hs : 0 ≤ s.re) : DifferentiableAt ℂ oddGamma s := by
  have h : 0 < (s + 1).re := by simp; linarith
  exact (gammaReal_diff h).comp s (differentiableAt_id.add_const 1)

theorem oddGamma_ne_zero {s : ℂ} (hs : 0 ≤ s.re) : oddGamma s ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private theorem gammaComplex_logDeriv :
    logDeriv Complex.Gammaℂ 1 =
      -((Real.eulerMascheroniConstant : ℂ) + Real.log (2 * π)) := by
  have hp : (2 : ℂ) * π ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  let f : ℂ → ℂ := fun z => (2 * (π : ℂ)) ^ (-z)
  have hdf : DifferentiableAt ℂ f 1 := differentiableAt_id.neg.const_cpow (Or.inl hp)
  have hf : f 1 ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  have he : Complex.Gammaℂ = fun z => 2 * (f * Complex.Gamma) z := by
    funext z
    rw [Complex.Gammaℂ_def, mul_assoc]
    rfl
  rw [he, logDeriv_const_mul _ _ two_ne_zero, logDeriv_mul _ hf
    (by rw [Complex.Gamma_one]; exact one_ne_zero) hdf
      Complex.hasDerivAt_Gamma_one.differentiableAt]
  change logDeriv (fun z : ℂ => (2 * (π : ℂ)) ^ (-z)) 1 + logDeriv Complex.Gamma 1 = _
  rw [Complex.logDeriv_const_cpow_neg hp, logDeriv_apply, Complex.hasDerivAt_Gamma_one.deriv,
    Complex.Gamma_one, Complex.ofReal_log (by positivity)]
  push_cast
  ring

theorem oddGamma_logDeriv_sum :
    logDeriv oddGamma 0 + logDeriv oddGamma 1 =
      -((Real.eulerMascheroniConstant : ℂ) + Real.log (2 * π)) := by
  have h1 : 0 < (1 : ℂ).re := by simp
  have h0 : logDeriv oddGamma 0 = logDeriv Complex.Gammaℝ 1 := by
    have hd := (hasDerivAt_id' (0 : ℂ)).add_const (1 : ℂ)
    change logDeriv (Complex.Gammaℝ ∘ fun s : ℂ => s + 1) 0 = _
    rw [logDeriv_comp (gammaReal_diff (by simp)) hd.differentiableAt,
      hd.deriv, zero_add, mul_one]
  have he : Complex.Gammaℝ * oddGamma = Complex.Gammaℂ :=
    funext Complex.Gammaℝ_mul_Gammaℝ_add_one
  rw [h0, ← logDeriv_mul _ (Complex.Gammaℝ_ne_zero_of_re_pos h1)
    (oddGamma_ne_zero h1.le) (gammaReal_diff h1) (oddGamma_diff h1.le), he]
  exact gammaComplex_logDeriv

/-- The archimedean completion, with the conductor left on the right-hand
side of the functional equation. -/
def oddCompleted (n : ℕ) (L : ℂ → ℂ) : ℂ → ℂ := (fun s => oddGamma s ^ n) * L

theorem oddCompleted_logDeriv (n : ℕ) {L : ℂ → ℂ} {s : ℂ} (hs : 0 ≤ s.re)
    (hd : DifferentiableAt ℂ L s) (hne : L s ≠ 0) :
    logDeriv (oddCompleted n L) s = n * logDeriv oddGamma s + logDeriv L s := by
  rw [oddCompleted, logDeriv_mul (f := fun z => oddGamma z ^ n) s (pow_ne_zero n (oddGamma_ne_zero hs)) hne
    ((oddGamma_diff hs).pow n) hd, logDeriv_fun_pow (oddGamma_diff hs)]

end Colmez
