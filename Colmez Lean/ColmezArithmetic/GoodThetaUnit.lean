import Lib.Shimura.ArcExtension

/-!
# The unit factor of a lift from one finite translation orbit

The integral-closure argument follows Axiom Math, c578e9b1, Apache 2.0,
`New/Derivatives/Vacuum/MarkedTranslationLift.lean`. The orbit calculation
does not assume a base-point-free linear system.
-/

noncomputable section
namespace Colmez.Local.ThetaLift


open New New.Variety CategoryTheory AlgebraicGeometry Complex

variable {O : Type} [CommRing O] [ValuativeArc O]

/-- Detect the normalization in the valuation ring by taking the power
around one torsion orbit, including its finite-order multiplier. -/
theorem unit_of_power {c χ : ℂ} {n : ℕ} (hn : n ≠ 0) (hχ : IsOfFinOrder χ)
    (h : ∃ d : Oˣ, algebraMap O ℂ d = c ^ n * χ) :
    ∃ e : Oˣ, algebraMap O ℂ e = c := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨m,hm,hperiod⟩ := hχ.exists_pow_eq_one
  have hn' := Nat.mul_ne_zero hn hm.ne'
  have heq : c ^ (n * m) = algebraMap O ℂ ((d : O) ^ m) := by
    rw [map_pow,hd,mul_pow,hperiod,mul_one,pow_mul]
  have hint : IsIntegral O c :=
    ⟨Polynomial.X ^ (n * m) - Polynomial.C ((d : O) ^ m),
      Polynomial.monic_X_pow_sub_C _ hn', by simp [heq]⟩
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hbpow : b ^ (n * m) = (d : O) ^ m := IsFractionRing.injective O ℂ (by simp [hb, heq])
  have hu : IsUnit b := (isUnit_pow_iff hn').mp (hbpow ▸ d.isUnit.pow m)
  exact ⟨hu.unit,hb⟩

theorem unit_of_orbit {c χ : ℂ} (v : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    (hχ : IsOfFinOrder χ) (hv : v 0 ≠ 0) (hp : v n = χ * v 0)
    (hstep : ∀ m, ∃ d : Oˣ, algebraMap O ℂ d * v m = c * v (m+1)) :
    ∃ e : Oˣ, algebraMap O ℂ e = c := by
  have h (m : ℕ) : ∃ d : Oˣ, algebraMap O ℂ d * v 0 = c ^ m * v m := by
    induction m with
    | zero => exact ⟨1,by simp⟩
    | succ m ih =>
      obtain ⟨d,hd⟩ := ih
      obtain ⟨b,hb⟩ := hstep m
      refine ⟨d*b,?_⟩
      rw [Units.val_mul,map_mul,mul_right_comm,hd,mul_right_comm,
        pow_succ,mul_assoc,hb,mul_assoc]
  obtain ⟨d,hd⟩ := h n
  rw [hp,← mul_assoc] at hd
  exact unit_of_power hn hχ ⟨d,mul_right_cancel₀ hv hd⟩


end Colmez.Local.ThetaLift
