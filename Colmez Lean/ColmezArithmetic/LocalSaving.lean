import ColmezArithmetic.LocalJet
import Colmez.MatrixCongruence

/-!
# From simultaneous direction changes to the Schur valuation

This step is insensitive to the way the matrix congruences are solved.
The same integral interpolation and the same changes can be used for
every translated section in a finite family.
-/

noncomputable section
namespace Colmez.Local

open New New.GL Finset Fintype

variable {I n m J : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype J] {κ : I → ℕ → ℕ} {p : ℕ} [hp : Fact p.Prime]
    {H : ℕ} {gain : ℝ}

/-- Pull back from matrix entries to the variables of the minor tests. -/
def pullback (u : Lists I n m ℂ_[p]) (F : MvPowerSeries (I × m × n) ℂ_[p]) :
    MvPowerSeries (Variables I m) ℂ_[p] :=
  MvPowerSeries.subst (fun x => linearSeries (substitution u x)) F

/-- A common determinant allowance for the integral pullbacks of all the
sections implies the sharp bound for every Schur entry, including zero. -/
theorem schur_saving
    (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (F : J → MvPowerSeries (I × m × n) ℂ_[p]) (hℓ : boxes κ (card m) ≤ H)
    (hlocal : ∀ y : I → n → ℕ → valRingCp p, ∃ A : Changes I m ℂ_[p],
      (p : ℝ) ^ (gain - boxes κ (card m) / (p - 1 : ℝ)) ≤ ‖multiplier κ A‖ ∧
      ∀ j, MatrixCongruence.IntegralThrough (valRingCp p) H
        (pullback (act (initial m (fun i a k => (y i a k : ℂ_[p]))) A) (F j))) :
    ∀ (j : J) (t : WeylIndex m κ) (s : WeylIndex n κ),
      ‖schurJet κ (F j) t s‖ ≤
        (p : ℝ) ^ (↑(card I * card m ^ 3 : ℕ) * (1 + Real.logb p H) - gain) := by
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨y, hy⟩ := simultaneous_schur hκ F
  obtain ⟨A, hA, hF⟩ := hlocal y
  intro j t s
  apply (hy j t s).trans
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hpp
    (gain - boxes κ (card m) / (p - 1 : ℝ)))
  apply (mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans
  rw [← norm_mul, jet_alternation, ← Real.rpow_add hpp]
  apply (operators_le t hℓ (hF j)).trans_eq
  congr 1
  ring

end Colmez.Local
