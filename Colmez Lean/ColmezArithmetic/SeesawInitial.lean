import ColmezArithmetic.SeesawRow
import Lib.Weil.Periods.Equivariant

/-!
# From the normalized Poincaré period to the initial seesaw period

The input is the normalized unfolding formula, with its finite translation
and the ordinary principal-level tests. The inverse translation on the
source cancels it. Scaling the covector undoes the Poincaré normalization,
and conjugation supplies the pairing with the transposed test.
-/

noncomputable section

open New New.Grading New.Space NumberField MeasureTheory
open scoped InnerProductSpace

namespace Colmez.Seesaw

/-- The two square-root factors in the normalized covector cancel the
covolume under the original Poincaré normalization. -/
theorem initial_covector_scale {v ν d w : ℝ} (hv : 0 < v) (hν : 0 < ν)
    (hd : 0 < d) (hw : 0 < w) :
    Real.sqrt (v * ν) * (d ^ (-(1 / 2 : ℝ)) *
      (v / (w * Real.sqrt (v * (ν * d))))) = v / (d * w) := by
  rw [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow, ← mul_assoc v ν d,
    Real.sqrt_mul (mul_pos hv hν).le]
  have h₁ := Real.sqrt_pos.mpr (mul_pos hv hν)
  have h₂ := Real.sqrt_pos.mpr hd
  field_simp
  rw [Real.sq_sqrt hd.le]

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- The normalized period determines the source coefficient on the
original forms. This supplies both equivariance and the initial integral
for every conjugate-type test of the first level. -/
theorem initial_row_pairing (hodd : Odd R.len)
    (J : Subgroup (Gf E (R.Y 0))) (a : GInf E (R.signs 0) → ℂ)
    (P : U →ₗ[ℂ] (R.space 0).Form a) (T : U ≃ₗ[ℂ] U)
    (F : U → AlgForm (R.X 0 ⊕ Unit) κ e) (η : Gf E (R.X 0 ⊕ Unit))
    (hT : ∀ φ, F (T φ) = algFormRep κ e η⁻¹ (F φ))
    (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i)) (hy : y 0 = 1)
    (t : (WeylIndex (R.X 0 ⊕ Unit) κ → ℂ) →ₗ[ℂ] ℂ)
    {d : ℝ} (hd : 0 < d)
    (hnorm : ∀ ψ (x : (R.space 0).Form a), HasLevel x J →
      ⟪x, d⁻¹ • P ψ⟫_ℂ =
        ∫ r : (R.grading 0 (Nat.zero_le _)).besselGroup,
          (R.grading 0 (Nat.zero_le _)).sourceFn t (algFormRep κ e η (F ψ)) r *
            star (x (r.val * (ξ 0, 1))) ∂(R.grading 0 (Nat.zero_le _)).besselMeasure) :
    let src := fun φ ↦ (R.grading 0 (Nat.zero_le _)).sourceFn ((d : ℂ) • t) (F φ)
    (∀ φ, (R.grading 0 (Nat.zero_le _)).IsEquivariant (src φ)) ∧
    ∀ φ (z : (R.space 0).Form (star a)), HasLevel z J →
      (∫ g, z g * (P.comp T.toLinearMap) φ g ∂(R.space 0).quotMeasure) =
        rowPeriod (withSource R (src φ)) ξ y 0 (Nat.zero_le _) z := by
  intro src
  refine ⟨fun φ ↦ isEquivariant_sourceFn _ (by simpa using hodd) _ _, ?_⟩
  intro φ z hz
  let x : (R.space 0).Form a := ⟨star z.val, by
    have h := z.2.conj
    rw [star_star] at h
    exact h⟩
  have hx : HasLevel x J := fun u hu g ↦ congrArg star (hz u hu g)
  have h := hnorm (T φ) x hx
  rw [hT, Representation.self_inv_apply, ← Complex.coe_smul, inner_smul_right,
    Complex.ofReal_inv] at h
  have hxz (g : G E (R.signs 0)) : star (x g) = z g := star_star _
  have hpair :
      (∫ g, z g * (P.comp T.toLinearMap) φ g ∂(R.space 0).quotMeasure) =
        ⟪x, P (T φ)⟫_ℂ := by
    change _ = ∫ g, star (x g) * P (T φ) g ∂(R.space 0).quotMeasure
    simp only [hxz, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hpair, ← mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd.ne') ⟪x, P (T φ)⟫_ℂ, h]
  simp only [rowPeriod, withSource, AnalyticRow.unfoldStageOn, src, sourceFn_smul_left,
    hxz, hy, mul_assoc, integral_const_mul]

end Colmez.Seesaw
