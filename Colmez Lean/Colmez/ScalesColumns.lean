import Colmez.ScalesRanks
import Colmez.EvaluationWindow

/-!
# The sequence of evaluated columns

The field of definition, the evaluation space and the number of
independent columns are allowed to vary. The two determinant inequalities
are proved by the columns. The convergence assertions follow from the
rounded scales and the error allowances in §§3 and 7–10.
-/

noncomputable section
namespace Colmez

open Filter Real
open scoped Real

/-- A single evaluated system. The common constants C and n are the
implied constant and a polynomial degree in the geometric bounds. -/
structure EvaluatedWindow (H d : ℝ) (β : ℕ → ℕ → ℝ) (Q n x : ℕ) (C : ℝ) where
  w : ImageWindow
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  J : Type
  [rows : Fintype J]
  L : Type
  [coordinates : Fintype L]
  r : ℕ
  columns : ImageColumns w β K J L r
  rank : w.m = Scales.m x
  weight : w.a = Scales.a Q x
  cutoff : w.Y = Scales.Y x
  rectangle : w.o = Scales.o Q x
  logWeight : w.L = Scales.L Q x
  marks : w.A = Scales.A x
  baseWeight : columns.b = Scales.b Q x
  degree : (columns.f : ℝ) ≤ C * Scales.T x
  rd_pos : 0 < w.rd
  root : |log w.rd| ≤ C * log x
  auxiliary : log w.M ∈ Set.Icc (20 * w.L) (22 * w.L)
  level : log w.N ∈ Set.Icc
    (w.m * log w.o + (w.m - 1) * log (w.M * w.rd / (2 * π)) - 15 / 2 * w.L)
    (w.m * log w.o + (w.m - 1) * log (w.M * w.rd / (2 * π)) - 15 / 2 * w.L + √w.L)
  complexBound : w.arch ≤ w.m * w.A * (log w.a.factorial +
    w.a * (log w.M + (2 * H + log (w.rd / d)))) - w.A * w.a * log w.N + w.archError
  arch : |w.archError| ≤ C * (w.m * columns.f * x ^ n * (w.o + 1) +
    (columns.f : ℝ) * w.a * log x)
  finite : |w.finiteError| ≤ C * (w.scale * ((1 + log w.Y) ^ 2 / Scales.D x) +
    w.m * columns.f * x ^ n * (w.o + w.Y))

attribute [local instance] EvaluatedWindow.field EvaluatedWindow.numberField
  EvaluatedWindow.rows EvaluatedWindow.coordinates

namespace EvaluatedWindow
variable {H d : ℝ} {β : ℕ → ℕ → ℝ} {Q n x : ℕ} {C : ℝ}
    (u : EvaluatedWindow H d β Q n x C)

theorem bounds (hQ : 0 < Q) (hx : 1 ≤ x)
    (hT : Scales.D x * Scales.A x = Scales.T x) (ho : Scales.Y x ≤ Scales.o Q x) :
    u.w.Bounds H d (primeWeight β u.w.Y) := by
  have hm : 0 < u.w.m := by rw [u.rank]; exact Nat.cast_pos.mpr (Scales.m_pos x)
  have ha : 0 < u.w.a := by
    rw [u.weight, Scales.a]
    exact Nat.mul_pos hx (Scales.b_pos hQ x)
  have hA : 0 < u.w.A := by
    rw [u.marks, Nat.cast_pos]
    by_contra! hz
    have hh := Scales.T_pos x
    rw [← hT, Nat.eq_zero_of_le_zero hz, mul_zero] at hh
    exact lt_irrefl _ hh
  have hO : 0 < u.w.o := by
    rw [u.rectangle]
    exact Nat.cast_pos.mpr ((Scales.Y_pos x).trans_le ho)
  have hM : 0 < u.w.M := by
    have hn : 0 ≤ u.w.M := by rw [u.columns.aux_eq]; positivity
    have hL : 1 ≤ u.w.L := by rw [u.logWeight]; exact Scales.L_one hQ x
    refine hn.lt_of_ne ?_
    intro e
    have he := u.auxiliary.1
    rw [← e, log_zero] at he
    linarith
  have hY : 0 < u.w.Y := by rw [u.cutoff]; exact Scales.Y_pos x
  have hratio : (u.w.a : ℝ) = u.w.o * u.w.Y := by
    rw [u.weight, u.rectangle, u.cutoff, ← Nat.cast_mul, Scales.o_mul_Y]
  exact u.columns.bounds H d hm ha hA hO hM u.rd_pos hY hratio u.level.1 u.complexBound

theorem sizes (hT : Scales.D x * Scales.A x = Scales.T x) :
    Scales.WindowSize Q n x C u.columns.f u.w := by
  refine ⟨u.rank, u.weight, u.cutoff, u.logWeight, Nat.cast_nonneg _, ?_,
    u.root, u.auxiliary, ?_, u.level.2, ?_, u.arch, u.finite⟩
  · rw [u.marks, mul_assoc, ← Nat.cast_mul, hT]
    exact u.degree
  · rw [u.columns.terminal_eq]
    exact_mod_cast u.columns.N.property.one_le
  · rw [u.columns.charge, u.baseWeight, u.columns.terminal_eq]

end EvaluatedWindow

/-- Independent choices at sufficiently large integers suffice. -/
structure EvaluatedWindows (H d : ℝ) (β : ℕ → ℕ → ℝ) where
  Q : ℕ
  n : ℕ
  C : ℝ
  hQ : 0 < Q
  hC : 0 ≤ C
  systems : ∀ᶠ x in atTop, Nonempty (EvaluatedWindow H d β Q n x C)

def EvaluatedWindows.imageSequence {H d : ℝ} {β : ℕ → ℕ → ℝ}
    (u : EvaluatedWindows H d β) : ImageSequence H d β := by
  apply Classical.choice
  apply Scales.imageSequence_exists (n := u.n) u.hQ u.hC
  filter_upwards [u.systems, eventually_ge_atTop 1, Scales.marks_count,
    Scales.Y_le_o u.hQ] with x hs hx hT ho
  obtain ⟨v⟩ := hs
  exact ⟨v.w, v.columns.f, v.bounds u.hQ hx hT ho, v.sizes hT⟩

end Colmez
