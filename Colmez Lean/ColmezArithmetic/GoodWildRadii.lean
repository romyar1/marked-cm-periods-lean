import ColmezArithmetic.FixedRadii
import Lib.GroupScheme.Tate.CarryWeightMinimum

/-!
# Identification of the residue and carry radii
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField Finset Fixed
open Tate.CarryWeightMinimum

/-- The printed rational radius is the real sum over all positive
Frobenius powers. The input may be any rational marking on the rows. -/
theorem carryRadius_eq {p h : ℕ} (hp : 1 < p) (hh : 0 < h) (d : ℕ → ℚ) (i : ℕ)
    {s : ℝ} (hs : HasSum (fun n : ℕ =>
      (d ((i+n+1) % h) : ℝ) * (p : ℝ)⁻¹ ^ (n+1)) s) :
    (CarryWeight.radius p h d i : ℝ) = s := by
  let f (n : ℕ) := (d ((i+n+1) % h) : ℝ) * (p : ℝ)⁻¹ ^ (n+1)
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have htail : HasSum (fun n => f (n+h)) (s * (p : ℝ)⁻¹ ^ h) := by
    refine (hs.mul_right _).congr_fun fun n => ?_
    dsimp only [f]
    rw [show i+(n+h)+1 = i+n+1+h by omega,Nat.add_mod_right,
      show n+h+1 = n+1+h by omega,pow_add,mul_assoc]
  have htotal := hs.unique ((hasSum_nat_add_iff (f := f) h).mp htail)
  have he := congrArg (fun z : ℝ => z * (p : ℝ)^h) htotal
  rw [add_mul,mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hp₀),mul_one,sum_mul] at he
  unfold CarryWeight.radius
  push_cast
  rw [div_eq_iff (sub_ne_zero.mpr (one_lt_pow₀ hp₁ hh.ne').ne'),mul_sub,mul_one,
    he,add_sub_cancel_left]
  apply sum_congr rfl
  intro n hn
  have hnh := mem_range.mp hn
  dsimp only [f]
  have hh' : (p : ℝ) ^ h = (p : ℝ) ^ (n+1) * (p : ℝ) ^ (h-1-n) := by
    rw [← pow_add,show n+1+(h-1-n) = h by omega]
  rw [mul_assoc,inv_pow,hh',inv_mul_cancel_left₀ (pow_ne_zero _ hp₀),mul_comm]

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]

theorem residueRadius_eq_carry (S : Set (E →ₐ[ℚ] K)) (τ : E →ₐ[ℚ] K)
    (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) {h r : ℕ} {d : ℕ → ℕ}
    (hh : 0 < h) (i : ℕ)
    (hr : (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.ramificationIdx ℤ = r)
    (hd : ∀ n : ℕ, residueMarked S τ p ι (n+1) = d ((i+n+1) % h)) :
    residueRadius S τ p ι = (CarryWeight.radius p.val h (rowCost d r) i : ℝ) := by
  symm
  apply carryRadius_eq p.property.one_lt hh
  refine (residueRadius_hasSum S τ p ι).congr_fun fun n => ?_
  rw [hd,hr,rowCost]
  push_cast
  rfl

end Colmez.Local.Good
