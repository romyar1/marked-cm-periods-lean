import ColmezArithmetic.ArchCoefficients
import Colmez.ArchError
import Colmez.ArchShort

/-!
# The remaining polynomial part of the archimedean allowance

A common polynomial P bounds the rank parameters and the logarithms
of the levels and of the counting moduli. The cost below includes the
source dimension, every class tuple, all gluing vectors, the external
coefficients and the terminal restriction. The negative main term of
the restriction is already kept separately in the window.
-/

noncomputable section

namespace Colmez.Arch

open NumberField New Finset Fintype Real

variable {P : ℝ} {f r m D M N : ℕ}

theorem classCost_bound (hP : 1 ≤ P) (hr : (r : ℝ) ≤ P)
    (hc : |log (1 + 2 * (Frame.radius f r D : ℝ))| ≤ P)
    (hG : |log (↑(M * N : ℕ) : ℝ)| ≤ 2 * P) :
    |classCost f r D (M * N)| ≤ 8 * f * P ^ 3 := by
  have hp : 0 ≤ P := zero_le_one.trans hP
  unfold classCost
  apply (abs_add_le _ _).trans
  simp only [abs_mul, Nat.abs_cast]
  apply (add_le_add (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _))).trans
  push_cast
  calc
    _ ≤ 4 * f * P ^ 2 * P + 2 * f * P ^ 2 * (2 * P) := by gcongr
    _ = _ := by ring

theorem sourceCost_bound {a A : ℕ} (hP : 1 ≤ P) (hr : (r : ℝ) ≤ P)
    (hA : A ≤ f) (ha : |log (r + (a : ℝ))| ≤ P)
    (hc : |log (1 + 2 * (Frame.radius f r D : ℝ))| ≤ P)
    (hG : |log (↑(M * N : ℕ) : ℝ)| ≤ 2 * P) :
    |sourceCost f r D (M * N) a A| ≤ 9 * f * P ^ 3 := by
  have hp : 0 ≤ P := zero_le_one.trans hP
  unfold sourceCost
  apply (abs_add_le _ _).trans
  simp only [abs_mul, Nat.abs_cast]
  have hb : (↑(r * A : ℕ) : ℝ) * |log (r + (a : ℝ))| ≤ P * f * P := by
    rw [Nat.cast_mul]
    gcongr
  apply (add_le_add (classCost_bound hP hr hc hG) hb).trans
  have hh : P * (f : ℝ) * P ≤ P * f * P * P := le_mul_of_one_le_right (by positivity) hP
  linarith

theorem coefficientCost_bound (hP : 1 ≤ P) (hr : (r : ℝ) ≤ P)
    (hM : |log (M : ℝ)| ≤ P) (hN : |log (N : ℝ)| ≤ P) :
    |coefficientCost f m r M N| ≤ 8 * f * m * P ^ 3 := by
  have hp : 0 ≤ P := zero_le_one.trans hP
  have hr₂ : (r : ℝ) ≤ P ^ 2 := hr.trans (le_self_pow₀ hP (by decide))
  rw [coefficientCost, abs_mul, abs_of_nonneg (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
  simp only [abs_mul, Nat.abs_cast]
  push_cast
  calc
    _ ≤ 2 * (3 * f * m * P ^ 2 * P + f * m * P ^ 2 * P) := by gcongr
    _ = _ := by ring

theorem classCoefficientCost_bound (X : ℕ → Type) [∀ j, Fintype (X j)]
    (hP : 1 ≤ P) (hr : ∀ j ≤ m, (Fintype.card (X j) : ℝ) ≤ P)
    (hc : ∀ j < m, |log (1 + 2 * (Frame.radius f (Fintype.card (X j)) D : ℝ))| ≤ P)
    [NeZero M] [NeZero N] (hM : |log (M : ℝ)| ≤ P) (hN : |log (N : ℝ)| ≤ P) :
    |classCoefficientCost X f m D M N| ≤ 24 * f * m * P ^ 3 := by
  have hG : |log (↑(M * N : ℕ) : ℝ)| ≤ 2 * P := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.out : M ≠ 0)) (Nat.cast_ne_zero.mpr (NeZero.out : N ≠ 0)), two_mul]
    exact (abs_add_le _ _).trans (add_le_add hM hN)
  have hs : |∑ j : Fin m, classCost f (Fintype.card (X j.val)) D (M * N)| ≤
      m * (8 * (f : ℝ) * P ^ 3) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := univ) fun (j : Fin m) _ =>
      classCost_bound (M := M) (N := N) hP (hr j.val j.isLt.le) (hc j.val j.isLt) hG
  unfold classCoefficientCost
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (add_le_add (coefficientCost_bound hP (hr m le_rfl) hM hN)
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)

namespace Restriction

variable {I : Type} [Fintype I] (d : Restriction I)

theorem branch_bound (hP : 1 ≤ P) (hH : (d.H : ℝ) ≤ P)
    (hb : (d.boxes r : ℝ) ≤ Fintype.card I * P ^ 2)
    (hlog : |log (d.boxes r)| ≤ P) (hN : |log (N : ℝ)| ≤ P) :
    |d.cost r N| ≤ 7 * Fintype.card I * d.m * P ^ 3 := by
  have hm : 1 ≤ (d.m : ℝ) := by
    exact_mod_cast (show 1 ≤ d.m from card_pos.mpr ⟨d.k, d.start⟩)
  have hp := zero_le_one.trans hP
  have hH₂ : (d.H : ℝ) ≤ P ^ 2 := hH.trans (le_self_pow₀ hP (by decide))
  rw [cost]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, Nat.abs_cast, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  calc
    _ ≤ 6 * (Fintype.card I * P ^ 2) * P + Fintype.card I * d.m * P ^ 2 * P := by
      gcongr
    _ ≤ 6 * (Fintype.card I * P ^ 2) * P * d.m + Fintype.card I * d.m * P ^ 2 * P :=
      add_le_add (le_mul_of_one_le_right (by positivity) hm) le_rfl
    _ = _ := by ring

variable (X : ℕ → Type) [∀ j, Fintype (X j)]

/-- The bounds involve only the raw ranks, the logarithms of the levels
and moduli, and the number of charged boxes in the restriction. -/
structure Size (D M N r : ℕ) (P : ℝ) : Prop where
  one : 1 ≤ P
  ranks : ∀ j ≤ d.m, (Fintype.card (X j) : ℝ) ≤ P
  radius : ∀ j < d.m, |log (1 + 2 *
    (Frame.radius (Fintype.card I) (Fintype.card (X j)) D : ℝ))| ≤ P
  logM : |log (M : ℝ)| ≤ P
  logN : |log (N : ℝ)| ≤ P
  weight : |log (Fintype.card (X 0) + (d.a : ℝ))| ≤ P
  height : (d.H : ℝ) ≤ P
  boxes : (d.boxes r : ℝ) ≤ Fintype.card I * P ^ 2
  logBoxes : |log (d.boxes r)| ≤ P

variable {d X}

/-- The full cost with all multiplicities is bounded by 40 f m P³. -/
theorem Size.total [NeZero M] [NeZero N] (h : d.Size X D M N r P) :
    |sourceCost (Fintype.card I) (Fintype.card (X 0)) D (M * N) d.a d.marks.card +
      classCoefficientCost X (Fintype.card I) d.m D M N + d.cost r N| ≤
        40 * Fintype.card I * d.m * P ^ 3 := by
  have hp := zero_le_one.trans h.one
  have hm : 0 < d.m := card_pos.mpr ⟨d.k, d.start⟩
  have hm' : 1 ≤ (d.m : ℝ) := by exact_mod_cast hm
  have hG : |log (↑(M * N : ℕ) : ℝ)| ≤ 2 * P := by
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (NeZero.out : M ≠ 0))
      (Nat.cast_ne_zero.mpr (NeZero.out : N ≠ 0)), two_mul]
    exact (abs_add_le _ _).trans (add_le_add h.logM h.logN)
  have hs := sourceCost_bound (M := M) (N := N) h.one (h.ranks 0 hm.le)
    (Finset.card_le_univ d.marks) h.weight (h.radius 0 hm) hG
  have hs' := hs.trans (le_mul_of_one_le_right (by positivity) hm')
  have hc := classCoefficientCost_bound X h.one h.ranks h.radius h.logM h.logN
  have hb := d.branch_bound h.one h.height h.boxes h.logBoxes h.logN
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hs' hc)) hb).trans_eq (by ring)

/-- The exact `otherSize` bound used by the archimedean constructor. -/
theorem Size.window [NeZero M] [NeZero N] {x n : ℕ} {C : ℝ} (hC : 80 ≤ C)
    (h : d.Size X D M N r ((x : ℝ) ^ n)) :
    |sourceCost (Fintype.card I) (Fintype.card (X 0)) D (M * N) d.a d.marks.card +
      classCoefficientCost X (Fintype.card I) d.m D M N + d.cost r N| ≤
        d.m * (C / 2 * (Fintype.card I * (x : ℝ) ^ (3 * n) * (d.o + 1))) := by
  apply h.total.trans
  rw [pow_mul']
  calc
    _ = d.m * (40 * (Fintype.card I * ((x : ℝ) ^ n) ^ 3 * 1)) := by ring
    _ ≤ _ := by
      have h₁ : (40 : ℝ) ≤ C / 2 := by linarith
      have h₂ : 1 ≤ (d.o : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
      gcongr

end Restriction

end Colmez.Arch
