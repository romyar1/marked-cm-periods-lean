import Lib.General.Algebra.IntegralPowerSeries

/-!
# Logarithmic derivatives of formal frame comparisons

The formulas use the inverse of a normalized formal series. No choice
of logarithm and no division by a factorial is required.
-/

noncomputable section
namespace Colmez.Local.Ordinary

open New MvPowerSeries

variable {σ τ K : Type} [Field K]

def gradient (U : MvPowerSeries σ K) (i : σ) : MvPowerSeries σ K := pderiv i U * U⁻¹

def hessian (U : MvPowerSeries σ K) (i j : σ) : MvPowerSeries σ K := pderiv j (gradient U i)

theorem gradient_mul_self {U : MvPowerSeries σ K} (hu : U.constantCoeff = 1) (i : σ) :
    gradient U i * U = pderiv i U := by
  rw [gradient, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp [hu]), mul_one]

theorem gradient_mul {U V : MvPowerSeries σ K} (hu : U.constantCoeff = 1)
    (hv : V.constantCoeff = 1) (i : σ) :
    gradient (U * V) i = gradient U i + gradient V i := by
  symm
  apply (MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp [hu, hv] :
    constantCoeff (U * V) ≠ 0)).mpr
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul,
    ← mul_assoc, gradient_mul_self hu, mul_left_comm (gradient V i), gradient_mul_self hv]
  ring

theorem hessian_mul {U V : MvPowerSeries σ K} (hu : U.constantCoeff = 1)
    (hv : V.constantCoeff = 1) (i j : σ) :
    hessian (U * V) i j = hessian U i j + hessian V i j := by
  rw [hessian, gradient_mul hu hv, map_add]
  rfl

theorem origin_subst [Fintype σ] (u : σ → MvPowerSeries τ K)
    (hu : ∀ i, (u i).constantCoeff = 0) (F : MvPowerSeries σ K) :
    (subst u F).constantCoeff = F.constantCoeff := by
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero hu), finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ := d.support_nonempty_iff.mpr hd
    simp [Finsupp.prod, Finset.prod_eq_zero hi, hu, zero_pow (d.mem_support_iff.mp hi)]

/-- Three blocks of variables X,Y,Z. -/
abbrev Triple (σ : Type) := Fin 3 × σ

variable [Fintype σ] (a b c : σ → K)

def linear (i : σ) : MvPowerSeries (Triple σ) K :=
  C (a i) * X (0, i) + C (b i) * X (1, i) + C (c i) * X (2, i)

omit [Fintype σ] in
theorem linear_zero (i : σ) : constantCoeff (linear a b c i) = 0 := by simp [linear]

def pull : MvPowerSeries σ K →ₐ[K] MvPowerSeries (Triple σ) K :=
  substAlgHom (hasSubst_of_constantCoeff_zero (linear_zero a b c))

@[simp] theorem pull_origin (F : MvPowerSeries σ K) :
    (pull a b c F).constantCoeff = F.constantCoeff := by
  rw [pull, substAlgHom_apply, origin_subst _ (linear_zero a b c)]

theorem pull_derivative_X (F : MvPowerSeries σ K) (i : σ) :
    pderiv (0, i) (pull a b c F) = C (a i) * pull a b c (pderiv i F) := by
  classical
  rw [pull, substAlgHom_apply, pderiv_subst (hasSubst_of_constantCoeff_zero (linear_zero a b c))]
  simp [linear, pderiv_X, Pi.single_apply, mul_comm]

theorem pull_derivative_Y (F : MvPowerSeries σ K) (j : σ) :
    pderiv (1, j) (pull a b c F) = C (b j) * pull a b c (pderiv j F) := by
  classical
  rw [pull, substAlgHom_apply, pderiv_subst (hasSubst_of_constantCoeff_zero (linear_zero a b c))]
  simp [linear, pderiv_X, Pi.single_apply, mul_comm]

theorem gradient_pull {U : MvPowerSeries σ K} (hu : U.constantCoeff = 1) (i : σ) :
    gradient (pull a b c U) (0, i) = C (a i) * pull a b c (gradient U i) := by
  symm
  apply (MvPowerSeries.eq_mul_inv_iff_mul_eq (by rw [pull_origin, hu]; exact one_ne_zero :
    constantCoeff (pull a b c U) ≠ 0)).mpr
  rw [mul_assoc, ← map_mul, gradient_mul_self hu, pull_derivative_X]

theorem hessian_pull {U : MvPowerSeries σ K} (hu : U.constantCoeff = 1) (i j : σ) :
    hessian (pull a b c U) (0, i) (1, j) =
      C (a i) * C (b j) * pull a b c (hessian U i j) := by
  rw [hessian, gradient_pull a b c hu, Derivation.leibniz, pderiv_C, smul_zero,
    add_zero, smul_eq_mul, pull_derivative_Y, mul_assoc]
  rfl

end Colmez.Local.Ordinary
