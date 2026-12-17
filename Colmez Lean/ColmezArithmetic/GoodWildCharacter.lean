import ColmezArithmetic.GoodWild

/-!
# The support congruence from Teichmüller equivariance
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries
open Tate.CarryWeightMinimum Tate.LeadingCoefficient

variable {p h : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {ζ : ℂ_[p]}

/-- Diagonal Teichmüller action in each row. -/
def rowAction (d : ℕ → ℕ) (ζ : ℂ_[p]) (x : Coord h d) : ℂ_[p] := ζ ^ (p ^ (x.1 : ℕ))

def RowEquivariant (ζ : ℂ_[p]) (F : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]) : Prop :=
  ∀ x, rescale (rowAction d ζ) (F x) = C (rowAction d ζ x) * F x

private theorem row_exponent (d : ℕ → ℕ) (a : Coord h d →₀ ℕ) (ζ : ℂ_[p]) :
    (a.prod (fun x n => rowAction d ζ x ^ n)) =
      ζ ^ (∑ s ∈ Finset.range h, rowSum d (toFamily d a) s * p ^ s) := by
  have hh : (∑ s ∈ Finset.range h, rowSum d (toFamily d a) s * p ^ s) =
      ∑ x : Coord h d, p ^ (x.1 : ℕ) * a x := by
    simpa only [rowSum,Finset.sum_mul,Finset.mul_sum,mul_comm] using
      sum_toFamily a (fun s _ n => n * p ^ s)
  rw [hh,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),← Finset.prod_pow_eq_pow_sum]
  simp only [rowAction,pow_mul]

theorem RowEquivariant.congruence (hh : 0 < h)
    (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {F : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]} (hF : RowEquivariant ζ F)
    (x : Coord h d) (a : Coord h d →₀ ℕ) (ha : coeff a (F x) ≠ 0) :
    ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ) := by
  have hp := one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.ne'
  have hq : 0 < p ^ h - 1 := Nat.sub_pos_of_lt hp
  have he := congrArg (coeff a) (hF x)
  rw [coeff_rescale,coeff_C_mul,row_exponent] at he
  have he' := mul_right_cancel₀ ha he
  have hm : p ^ (x.1 : ℕ) ≡ (∑ s ∈ Finset.range h, rowSum d (toFamily d a) s * p ^ s)
      [MOD p ^ h - 1] := by
    apply hζ.pow_inj (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
    rw [hζ.eq_orderOf,pow_mod_orderOf,pow_mod_orderOf]
    exact he'.symm
  have hd := Nat.modEq_iff_dvd.mp hm
  rw [Nat.cast_sub hp.le] at hd
  push_cast at hd
  exact hd

end Colmez.Local.Good
