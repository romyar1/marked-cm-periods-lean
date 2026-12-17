import ColmezArithmetic.GoodInverse

/-!
# Bookkeeping for the predecessor terms of a marked formal logarithm
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries

variable {I : Type}

/-- A chain of u positive Frobenius steps between marked positions.
The sum d of the lengths is the exponent in the corresponding p-power
monomial. We allow additional marks between consecutive positions. -/
inductive Run (R : I → I → ℕ → Prop) : I → I → ℕ → ℕ → Prop
  | one {i j : I} {d : ℕ} : 0 < d → R i j d → Run R i j d 1
  | next {i j k : I} {d u l : ℕ} : Run R i j d u → 0 < l → R j k l →
      Run R i k (d+l) (u+1)

variable {R : I → I → ℕ → Prop} {i j : I} {d u : ℕ}

theorem Run.positive (h : Run R i j d u) : 0 < d := by
  cases h with
  | one hd _ => exact hd
  | next _ hl _ => exact Nat.add_pos_right _ hl

theorem Run.gain (h : Run R i j d u) {p : ℝ} (hp : 1 ≤ p) {ρ : I → ℝ}
    (hρ : ∀ i j l, 0 < l → R i j l → 1 + ρ j ≤ p ^ l * ρ i) :
    (u : ℝ) + ρ j ≤ p ^ d * ρ i := by
  induction h with
  | one hd he => simpa using hρ _ _ _ hd he
  | @next j k d u l _ hl h₁ ih =>
    have hp0 : 0 ≤ p := zero_le_one.trans hp
    rw [Nat.cast_add,Nat.cast_one,pow_add,mul_comm (p ^ d),mul_assoc]
    calc
      _ = (u : ℝ) + (1 + ρ k) := by ring
      _ ≤ p ^ l * u + p ^ l * ρ j := add_le_add
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp)) (hρ _ _ _ hl h₁)
      _ = p ^ l * (u + ρ j) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

variable {p : ℕ} [Fact p.Prime]

/-- This is the sparse support and denominator statement for the
nonlinear part of the logarithm in marked coordinates. -/
def LogShape (R : I → I → ℕ → Prop) (H : I → MvPowerSeries I ℂ_[p]) : Prop :=
  ∀ i m, coeff m (H i) ≠ 0 → ∃ j d u, Run R j i d u ∧
    m = Finsupp.single j (p ^ d) ∧ ‖coeff m (H i)‖ ≤ (p : ℝ) ^ u

theorem LogShape.strict {H : I → MvPowerSeries I ℂ_[p]} (h : LogShape R H)
    (i : I) (m : I →₀ ℕ) (hm : m.degree ≤ 1) : coeff m (H i) = 0 := by
  by_contra he
  obtain ⟨j,d,u,hR,rfl,_⟩ := h i m he
  rw [Finsupp.degree_single] at hm
  exact (not_lt.mpr hm) (one_lt_pow₀ (Fact.out : p.Prime).one_lt hR.positive.ne')

end Colmez.Local.Good
