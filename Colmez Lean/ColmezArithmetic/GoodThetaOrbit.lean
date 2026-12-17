import ColmezArithmetic.GoodThetaUnit

/-!
# Cancellation of the diagonal exponential around the finite orbit
-/

noncomputable section
namespace Colmez.Local.ThetaLift


open New New.Variety Complex

variable {V O : Type} [FinComplexSpace V] [CommRing O] [ValuativeArc O]
    (B : RealComplexForm V) (a : V)

private theorem exponent (m : ℕ) :
    -(B (m • a) (m • a) / 2) + -(B a (m • a) + B a a / 2) =
      -(B ((m+1) • a) ((m+1) • a) / 2) := by
  simp only [map_nsmul,smul_apply,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem unit_of_coefficient {c χ : ℂ} (x : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    (hχ : IsOfFinOrder χ) (hx : x 0 ≠ 0)
    (hp : x n = χ * exp (B (n • a) (n • a) / 2) * x 0)
    (hstep : ∀ m, ∃ d : Oˣ, x m * algebraMap O ℂ d =
      c * exp (-(B a (m • a) + B a a / 2)) * x (m+1)) :
    ∃ e : Oˣ, algebraMap O ℂ e = c := by
  let v (m : ℕ) := exp (-(B (m • a) (m • a) / 2)) * x m
  have hv : v 0 = x 0 := by simp [v]
  apply unit_of_orbit v hn hχ (by rw [hv]; exact hx)
  · rw [hv]
    dsimp only [v]
    rw [hp,exp_neg]
    field_simp [exp_ne_zero]
  intro m
  obtain ⟨d,hd⟩ := hstep m
  refine ⟨d,?_⟩
  dsimp only [v]
  rw [mul_comm (algebraMap O ℂ _),mul_assoc,hd,← exponent B a m,exp_add]
  ring


end Colmez.Local.ThetaLift
