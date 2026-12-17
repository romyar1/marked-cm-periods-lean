import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Norms on a discrete valuation ring

An embedding into a normed field that carries the DVR into its closed
unit ball has an exponential norm law. It is sufficient to know the
value on one uniformizer, with no choice of normalized valuation.
-/

noncomputable section
open IsDiscreteValuationRing Real
namespace SharedLean.CM

variable {R L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [NormedField L] (φ : R →+* L)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem norm_unit_of_bounded (h : ∀ x, ‖φ x‖ ≤ 1) (u : Rˣ) : ‖φ u‖ = 1 := by
  refine le_antisymm (h _) ?_
  calc
    1 = ‖φ (u : R)‖ * ‖φ (↑u⁻¹ : R)‖ := by rw [← norm_mul, ← map_mul]; simp
    _ ≤ ‖φ (u : R)‖ := mul_le_of_le_one_right (norm_nonneg _) (h _)

theorem dvr_norm (hi : Function.Injective φ) (h : ∀ x, ‖φ x‖ ≤ 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧
      ∀ y : R, y ≠ 0 → ‖φ y‖ = exp (-((addVal R y).toNat : ℝ) * δ) := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  have hp : 0 < ‖φ π‖ := norm_pos_iff.mpr (fun e => hπ.ne_zero (hi (e.trans (map_zero φ).symm)))
  refine ⟨-log ‖φ π‖, neg_nonneg.mpr (log_nonpos hp.le (h π)), ?_⟩
  intro y hy
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hy hπ
  rw [addVal_def' u hπ n, ENat.toNat_natCast, neg_mul_neg, exp_nat_mul, exp_log hp,
    map_mul, map_pow, norm_mul, norm_pow, norm_unit_of_bounded φ h, one_mul]

end SharedLean.CM
