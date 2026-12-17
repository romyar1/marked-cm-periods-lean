import Colmez.ArchRows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The Gaussian factor and its mean in the Haar normalization of §7 -/

noncomputable section
namespace Colmez.Arch

open Finset Real

/-- The logarithm of the squared packing factor in complex dimension d. -/
def packing (d : ℕ) (a : ℝ) : ℝ :=
  -((2 * d + 1 : ℕ) : ℝ) * log (1 - exp (-a / 4))

/-- Log supremum for a product of h cells, given the rank-one log norm u. -/
def vacuum (h d : ℕ) (a u : ℝ) : ℝ := h * u + packing d a / 2

theorem vacuum_sq (h d : ℕ) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    exp (vacuum h d a u) ^ 2 =
      (exp u ^ h) ^ 2 * (1 / (1 - exp (-a / 4)) ^ (2 * d + 1)) := by
  have he : 0 < 1 - exp (-a / 4) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [vacuum, exp_add, mul_pow, exp_nat_mul, ← exp_nat_mul (packing d a / 2) 2, packing]
  have hh (z : ℝ) : ((2 : ℕ) : ℝ) * (-(↑(2 * d + 1 : ℕ)) * z / 2) =
      -((↑(2 * d + 1 : ℕ) : ℝ) * z) := by push_cast; ring
  rw [hh, exp_neg, exp_nat_mul, exp_log he, one_div]

/-- A fixed geometric decay rate costs a constant times the dimension,
including the constant term needed in dimension zero. -/
theorem packing_linear (d : ℕ) (a : ℝ) :
    packing d a = (2 * (d : ℝ) + 1) * (-log (1 - exp (-a / 4))) := by
  unfold packing
  push_cast
  ring

variable {S : Type*} [Fintype S] [Nonempty S]

/-- The height of a fixed multiple of the stage variety is computed on
a product of bottom varieties. The integer multiplicity cancels. -/
theorem vacuum_mean (h d f : ℕ) (a : ℝ) (u : S → ℝ) {F B : ℝ} {e : ℕ} (he : 0 < e)
    (hprod : (e : ℝ) * F = e * (f * B))
    (hbost : mean u = F / 2 + f / 4 * log (2 * Real.pi)) :
    mean (fun σ => 2 * vacuum h d a (u σ)) =
      (h : ℝ) * f * (B + log (2 * Real.pi) / 2) + packing d a := by
  have hF := mul_left_cancel₀ (Nat.cast_pos.mpr he : (0 : ℝ) < e).ne' hprod
  unfold vacuum
  rw [mean_mul, mean_add, mean_const, mean_mul, hbost, hF]
  ring

/-- Log squared cost of a single Schur jet. B controls the squared
absolute coefficient sum and v is the log norm of the moved vacuum. -/
def edgeCost (d H : ℕ) (B v rowsCost : ℝ) : ℝ :=
  B + 2 * v + rowsCost + 2 * d * log (2 * (H : ℝ) + 2)

theorem edgeCost_exp (d H : ℕ) (B v rowsCost : ℝ) :
    exp (B / 2) * (exp (v + rowsCost / 2) * (2 * (H : ℝ) + 2) ^ d) =
      exp (edgeCost d H B v rowsCost / 2) := by
  have h : 0 < 2 * (H : ℝ) + 2 := by positivity
  rw [edgeCost, show (B + 2 * v + rowsCost + 2 * d * log (2 * (H : ℝ) + 2)) / 2 =
    B / 2 + ((v + rowsCost / 2) + d * log (2 * (H : ℝ) + 2)) by ring,
    exp_add (B / 2), exp_add (v + _), exp_nat_mul, exp_log h]

end Colmez.Arch
