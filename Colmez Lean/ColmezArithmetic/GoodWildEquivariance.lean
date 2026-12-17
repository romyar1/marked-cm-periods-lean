import ColmezArithmetic.GoodWildCharacter
import ColmezArithmetic.GoodWildLift

/-!
# Recovering the row character of a formal factor
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary
open Tate.LeadingCoefficient

variable {p h : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {I : Type}
    {ζ : ℂ_[p]} {s : Fin h} {u v : I → ℂ_[p]}
    {A : Coord h d → MvPowerSeries I ℂ_[p]}
    {G : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]}

/-- The p-power characters of a primitive residue-field root on
distinct rows are distinct, also when p = 2. -/
theorem row_separated (hζ : IsPrimitiveRoot ζ (p ^ h - 1)) {i j : Fin h}
    (he : ζ ^ (p ^ i.val) = ζ ^ (p ^ j.val)) : i = j := by
  by_cases hh : 1 < h
  · have hp := (Fact.out : p.Prime).one_lt
    have hlt (k : Fin h) : p ^ k.val < p ^ h - 1 := by
      have h₁ : 1 < p ^ (h-1) := one_lt_pow₀ hp (by omega)
      have h₂ := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp)
        (show k.val ≤ h-1 by omega)
      have h₃ := Nat.mul_le_mul_left (p ^ (h-1)) hp
      rw [← pow_succ,show h-1+1 = h by omega] at h₃
      omega
    exact Fin.ext ((pow_right_strictMono₀ hp).injective (hζ.pow_inj (hlt i) (hlt j) he))
  exact Fin.ext (by omega)

theorem row_tangent (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    (hz : ∀ x, rescale u (A x) = C (rowAction d ζ x) * A x) {i : I}
    (hu : u i = ζ ^ (p ^ s.val)) (x : Coord h d) (hx : x.1 ≠ s) :
    coeff (Finsupp.single i 1) (A x) = 0 := by
  by_contra hn
  have he := congrArg (coeff (Finsupp.single i 1)) (hz x)
  rw [coeff_rescale,Finsupp.prod_single_index (h := fun k n => u k ^ n) (pow_zero _),
    pow_one,hu,coeff_C_mul] at he
  exact hx (row_separated hζ (mul_right_cancel₀ hn he).symm)

theorem SplitCoordinates.equivariant [Fintype I] (H : SplitCoordinates A)
    (hz : ∀ x, rescale u (A x) = C (rowAction d ζ x) * A x)
    (hg : ∀ x, (G x).subst A = rescale v (A x)) : RowEquivariant ζ G := by
  let D (x : Coord h d) : MvPowerSeries (Coord h d) ℂ_[p] := C (rowAction d ζ x) * X x
  have hd (x : Coord h d) : (D x).subst A = rescale u (A x) := by
    have ha := hasSubst_of_constantCoeff_zero H.origin
    unfold D
    rw [subst_mul ha,subst_C,subst_X ha,hz]
  intro x
  have he := H.commute hd hg x
  have hg' := hasSubst_of_constantCoeff_zero (H.centered hg)
  rw [show D x = C (rowAction d ζ x) * X x from rfl,subst_mul hg',subst_C,subst_X hg'] at he
  rw [rescale_eq_subst]
  have hd' : (rowAction d ζ : Coord h d → ℂ_[p]) • (X : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]) = D := by
    funext y
    simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,D]
  rw [hd']
  exact he

end Colmez.Local.Good
