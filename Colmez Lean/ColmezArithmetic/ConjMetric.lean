import New.Derivatives.Vacuum.HodgeSelfDualRealLattice

/-!
# Extract the exact tangent norms from the alternating pairing
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open New New.Arakelov NumberField ERH.Colmez
open scoped Classical ComplexConjugate

set_option maxHeartbeats 900000

private theorem hodge_single {I : Type} [Fintype I] [DecidableEq I] (v : I → ℂ)
    (i : I) (c : ℂ) : hodgePeriodPairing I v (Pi.single i c) =
      (v i * conj c).im / Real.pi := by
  have eval (w : I → ℂ) : hodgePeriodPairing I v w =
      (∑ k, (v k * conj (w k)).im) / Real.pi := rfl
  rw [eval]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

private theorem scalar_norm {d : ℕ} (hd : 0 < d) {s t q : ℂ}
    (hs : s ≠ 0) (hq : q ≠ 0)
    (h : ∀ c : ℂ, (-(d : ℂ) * (t / s) * q * conj (q*c)).im / Real.pi =
      -(d • ((1 * conj c).im / Real.pi))) :
    ‖s / q‖ ^ 2 = ‖s‖ * ‖t‖ := by
  let A := -(d : ℂ) * (t / s) * q * conj q
  have val (c : ℂ) : (A * conj c).im = (-(d : ℂ) * conj c).im := by
    have hv := h c
    rw [map_mul,← mul_assoc,one_mul,nsmul_eq_mul,← mul_div_assoc (d : ℝ),← neg_div] at hv
    have he := (div_left_inj₀ Real.pi_ne_zero).mp hv
    change (A * conj c).im = _ at he
    rw [he,neg_mul,Complex.neg_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,add_zero]
  have ae : A = -(d : ℂ) := by
    apply Complex.ext
    · simpa using congrArg Neg.neg (val Complex.I)
    · simpa using val 1
  have norm : (t / s) * q * conj q = 1 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne') : -(d : ℂ) ≠ 0)
    simpa only [A,mul_one,mul_assoc] using ae
  have he := congrArg (‖·‖) norm
  rw [norm_mul,norm_mul,norm_div,Complex.norm_conj,norm_one] at he
  have hss := norm_ne_zero_iff.mpr hs
  have hqq := norm_ne_zero_iff.mpr hq
  rw [norm_div]
  field_simp at he ⊢
  exact he.symm

/-- The geometric-mean identity for one simultaneous set of tangent axes. -/
theorem diagonal_norm {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {d : ℕ} (hd : 0 < d) (e : Fin n ≃ J)
    (p : (J → ℂ) → (Fin n → ℂ)) (R : (Fin n → ℂ) → Fin n → ℂ)
    {s t q : Fin n → ℂ} (hs : ∀ i, s i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hp : ∀ z i, p z i = q i * z (e i))
    (hr : ∀ z i, R z i = -(d : ℂ) * (t i / s i) * z i)
    (hh : ∀ x y, hodgePeriodPairing _ (R (p x)) (p y) = d • (fockForm J).riemannForm x y)
    (i : Fin n) : ‖s i / q i‖ ^ 2 = ‖s i‖ * ‖t i‖ := by
  apply scalar_norm hd (hs i) (hq i)
  intro c
  have he : p (Pi.single (e i) c) = Pi.single i (q i * c) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [hp]
    · rw [hp,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (e.injective.ne h),mul_zero]
  have eq := hh (Pi.single (e i) 1) (Pi.single (e i) c)
  have hneg (x y : J → ℂ) : (fockForm J).riemannForm x y = -hodgePeriodPairing J x y := by
    rw [hodgePeriodPairing_eq_neg_riemannForm,neg_neg]
  rw [he,hneg,hodge_single,hodge_single,hr,hp,Pi.single_eq_same,mul_one,
    smul_neg] at eq
  exact eq

end Colmez.Vacuum.IdealPeriods
