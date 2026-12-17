import SharedLean.Artin.Conjugate
import ColmezArithmetic.LineProduct
import ColmezArithmetic.ThetaEquation
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The dual of the induced line has the conjugate Euler product

Both the Dirichlet series and the Mellin transform use conjugation
of the argument as well as conjugation of the coefficients.
-/
noncomputable section
open SharedLean.Artin SharedLean.CM NumberField Finset
open scoped Classical ComplexConjugate
namespace Colmez
variable {G : Type*} [Group G] [Fintype G]

theorem inv_line_conj (χ : G →* ℂ) (g : G) : χ g⁻¹ = conj (χ g) := by
  have he : χ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hnorm := Complex.norm_eq_one_of_pow_eq_one he (orderOf_pos g).ne'
  rw [← Complex.inv_eq_conj hnorm]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])

theorem dual_ind_conj (H : Subgroup G) (χ : H →* ℂ) (g : G) :
    dual (H.indClassFun χ) g = conj (H.indClassFun χ g) := by
  let := Fintype.ofFinite (G ⧸ H)
  rw [ind_dual, Subgroup.indClassFun_apply, Subgroup.indClassFun_apply, map_sum]
  refine sum_congr rfl fun t _ => ?_
  split
  next => exact inv_line_conj χ _
  next => exact (map_zero _).symm

def reflected (L : ℂ → ℂ) : ℂ → ℂ := conj ∘ L ∘ conj

theorem reflected_diff {L : ℂ → ℂ} (h : Differentiable ℂ L) :
    Differentiable ℂ (reflected L) :=
  fun z => differentiableAt_conj_conj_iff.mpr (h (conj z))

theorem reflected_completed (n : ℕ) (L : ℂ → ℂ) (s : ℂ) :
    conj (oddCompleted n L (conj s)) = oddCompleted n (reflected L) s := by
  have h : conj s + 1 = conj (s + 1) := by simp
  simp only [oddCompleted, oddGamma, Pi.mul_apply, h, Complex.Gammaℝ_conj, map_mul,
    map_pow, starRingEnd_self_apply, reflected, Function.comp_apply]

set_option maxHeartbeats 600000 in
theorem FrobeniusData.artinExp_dual (D : FrobeniusData G) {u : G → ℂ}
    (h : ∀ x, dual u x = conj (u x)) (s : ℂ) :
    D.artinExp (dual u) s = reflected (D.artinExp u) s := by
  have hc (p n : ℕ) : D.coeff (dual u) p n = conj (D.coeff u p n) := by
    simp only [FrobeniusData.coeff, inertiaMean, h, map_mul, map_sum, map_inv₀, map_natCast]
  have ha (n : ℕ) : artinLogCoeff (D.coeff (dual u)) n = conj (artinLogCoeff (D.coeff u) n) := by
    unfold artinLogCoeff
    split <;> simp only [hc, map_div₀, map_natCast, map_zero]
  rw [reflected, Function.comp_apply, Function.comp_apply, artinExp, artinExp, ← Complex.exp_conj,
    LSeries, LSeries, Complex.conj_tsum]
  apply congrArg Complex.exp
  apply tsum_congr
  intro n
  have hp := Complex.conj_cpow (n : ℂ) s (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [map_natCast] at hp
  rw [LSeries.term, LSeries.term]
  split <;> simp only [map_zero, map_div₀, ha, ← hp]

end Colmez
