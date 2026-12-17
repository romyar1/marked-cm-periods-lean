import ColmezArithmetic.LocalPivot
import Colmez.MatrixCongruence

/-!
# Orthogonality of the transformed directions

The pivot kills the kept height-one pairings. In every other pairing
the source scale alone supplies a full factor of p. These are statements
in the valuation ring, before any map to its residue field.
-/

noncomputable section
namespace Colmez.Local

open New Finset Fintype Matrix

variable {I n m : Type} [DecidableEq I] [Fintype n] [Fintype m]
    {p : ℕ} [hp : Fact p.Prime]

/-- The combined lists, viewed as one family of vectors. -/
def vector {R : Type} (u : Lists I n m R) (i : I) (b : Position m) (x : n) : R :=
  u i b.1 x b.2

/-- The unscaled linear Lie coordinates, grouped by matrix cell. -/
def coordinates (u : Lists I n m (valRingCp p)) (i : I) :
    m × n → MvPowerSeries (Variables I m) ℂ_[p] :=
  MatrixCongruence.linearDirections (vector u i) (fun d b => MvPowerSeries.X (i, d, b))

namespace ExitPlan

variable (P : ExitPlan I)

/-- All pairings which occur in the truncated frame vanish modulo p. -/
def Orthogonal (p : ℕ) [Fact p.Prime] (u : Lists I n m (valRingCp p)) : Prop :=
  ∀ i, ∀ l ∈ P.exits i, ∀ a b : Position m,
    (p : valRingCp p) ∣ ∑ x, vector u i a x ^ p ^ l * vector u (P.target i l) b x

omit [DecidableEq I] in
theorem Orthogonal.gamma {P : ExitPlan I} {u : Lists I n m (valRingCp p)}
    (hu : P.Orthogonal p u) (H : ℕ) (i : I) (l : ℕ) (hl : l ∈ P.exits i) :
    MatrixCongruence.GammaCongruence (valRingCp p) H p l
      (coordinates u i) (coordinates u (P.target i l)) :=
  MatrixCongruence.gamma_of_directions H p l _ _ _ _ (hu i l hl)

/-- Choose one change per place and height. Its cost includes a single
target charge per incoming request, regardless of the list length. -/
theorem directions (m : Type) [Fintype m] (y : I → n → ℕ → valRingCp p) :
    ∃ A : Changes I m (valRingCp p),
      (∀ i (h : Fin (card m)), (p : ℝ) ^ (-(mass p (P.discard i h) * h.val) - (P.requests i).card) ≤
        ‖((A i h).det : ℂ_[p])‖) ∧
      P.Orthogonal p (act (initial m y) A) := by
  obtain ⟨T, hmark, hdet, htarget⟩ := P.pivots p m y
  choose r hr using fun i (h : Fin (card m)) => source_scale p (P.discard i h)
  let A : Changes I m (valRingCp p) := fun i h => r i h • T i h
  refine ⟨A, ?_, ?_⟩
  · intro i h
    have h₁ : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have h₀ := zero_lt_one.trans h₁
    change _ ≤ ‖(valRingCp p).subtype (r i h • T i h).det‖
    rw [det_smul, Fintype.card_fin, hdet, map_mul, map_pow, map_pow, map_natCast,
      norm_mul, norm_pow, norm_pow, norm_p_eq_inv, Subring.subtype_apply, (hr i h).1,
      ← Real.rpow_mul_natCast h₀.le, neg_mul, sub_eq_add_neg,
      ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_mul_natCast h₀.le,
      ← Real.rpow_add h₀, neg_one_mul]
    apply Real.rpow_le_rpow_of_exponent_le h₁.le
    split <;> simp
  · intro i l hl a b
    let j := P.target i l
    have hv (k : I) (c : Position m) (x : n) :
        vector (act (initial m y) A) k c x = r k c.1 * (initial m y k c.1 * T k c.1) x c.2 := by
      simp [vector, act, A, Matrix.mul_smul]
    simp_rw [hv, mul_pow]
    by_cases hd : l ∈ P.discard i a.1
    · exact dvd_sum fun x _ => dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left ((hr i a.1).2 l hd) _) _
    have hh : i ∈ P.marks ∧ a.1.val = 1 := by
      by_contra hn
      exact hd (by simp [discard, hn, hl])
    have hl' : l ∈ P.S := by
      by_contra hn
      exact hd (by simp [discard, hh, hl, hn])
    have ha : a.2.val = 0 := by have := a.2.isLt; omega
    rw [hmark i hh.1]
    simp only [Matrix.mul_one, initial, of_apply, ha]
    have h := dvd_mul_of_dvd_right (htarget i hh.1 l hl' b.1 b.2)
      (r i a.1 ^ p ^ l * r j b.1)
    rw [Finset.mul_sum] at h
    convert h using 2
    simp only [initial, j]
    ring

end ExitPlan
end Colmez.Local
