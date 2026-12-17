import Colmez.ArchVacuum
import Colmez.EvaluationWindow

/-!
# The archimedean inequality on the composed image

We retain the upper-chain norm at every intermediate rank. This is a
real number even when the edge spaces have different dimensions. The
summation estimate uses the absolute coefficient sum and the number of
stacked arguments, with no factor from the final Weyl dimension.
-/

noncomputable section
namespace Colmez.Arch

open Real Finset NumberField

/-- Numerical data of one edge. Here `d` is the dimension of the
complex matrix space, and `h` is the number of matrix entries per place.
The row lengths and the number of boxes are independent of σ. -/
structure Edge (S I : Type*) where
  r : ℕ
  H : ℕ
  d : ℕ
  h : ℕ
  B : ℝ
  rate : ℝ
  logNorm : S → ℝ
  row : I → ℕ → ℕ
  u : S → I → ℝ
  extra : ℕ
  cap : ℝ

variable {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]

namespace Edge

def cost (e : Edge S I) (σ : S) : ℝ :=
  edgeCost e.d e.H e.B (vacuum e.h e.d e.rate (e.logNorm σ))
    (layer e.r e.H e.row (e.u σ))

def error (e : Edge S I) : ℝ :=
  e.B + (2 * e.h * mean e.logNorm + packing e.d e.rate) +
    Fintype.card I * (1 + e.extra * (log e.H + e.cap)) +
    2 * e.d * log (2 * (e.H : ℝ) + 2)

structure Bounds [DecidableEq I] (e : Edge S I) (marks : Finset I) (a : ℕ) (v : ℝ) : Prop where
  positive : 0 < e.H
  cap_nonneg : 0 ≤ e.cap
  degree : ∀ i, ∃ b ≤ e.extra, (∑ j ∈ range e.r, e.row i j) =
    (if i ∈ marks then a else 0) + b
  boxes : ∀ i, ∑ j ∈ range e.r, e.row i j ≤ e.H
  marked : ∀ i ∈ marks, mean (fun σ => e.u σ i) = v
  tangent : ∀ i, mean (fun σ => e.u σ i) ≤ e.cap

theorem mean_cost [DecidableEq I] {e : Edge S I} {marks : Finset I} {a : ℕ} {v : ℝ}
    (he : e.Bounds marks a v) :
    mean e.cost ≤ marks.card * (log a.factorial + a * v) + e.error := by
  have h := mean_layer_le marks e.row e.u he.positive he.cap_nonneg he.degree he.boxes
    he.marked he.tangent
  unfold cost edgeCost vacuum error
  rw [mean_add, mean_add, mean_add, mean_const, mean_mul, mean_add, mean_mul,
    mean_const, mean_const]
  linarith

end Edge

/-- Iterating a bound on unsquared Weyl norms. -/
theorem chain_norm (x c : ℕ → ℝ) (m : ℕ) {b : ℝ} (h₀ : x 0 ≤ exp (b / 2))
    (he : ∀ j < m, x (j + 1) ≤ exp (c j / 2) * x j) :
    x m ≤ exp ((b + ∑ j ∈ range m, c j) / 2) := by
  induction m with
  | zero => simpa using h₀
  | succ m ih =>
    apply (he m (Nat.lt_succ_self _)).trans
    apply (mul_le_mul_of_nonneg_left (ih (fun j hj => he j (by omega))) (exp_pos _).le).trans_eq
    rw [← exp_add, sum_range_succ]
    congr 1
    ring

def totalCost (m : ℕ) (stack coeff source branch penalty : ℝ) (c : ℕ → ℝ) :=
  stack + coeff + source + branch - penalty + ∑ j ∈ range m, c j

/-- The archimedean matrix inequality for the class expansion of one
column. The scalar norm loss on restriction is represented by `penalty`. -/
theorem stack_norm {P T V : Type*} [Fintype P] [Fintype T] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {stack coeff source branch penalty : ℝ} (m : ℕ) (c : ℕ → ℝ)
    (z : P → V) (α : P → T → ℂ) (v : P → T → V) (x : P → T → ℕ → ℝ)
    (hz : ∀ p, z p = ∑ t, α p t • v p t)
    (hp : (Fintype.card P : ℝ) ≤ exp stack)
    (hα : ∀ p, ∑ t, ‖α p t‖ ≤ exp (coeff / 2))
    (hin : ∀ p t, x p t 0 ≤ exp (source / 2))
    (he : ∀ p t j, j < m → x p t (j + 1) ≤ exp (c j / 2) * x p t j)
    (hout : ∀ p t, ‖v p t‖ ≤ exp ((branch - penalty) / 2) * x p t m) :
    ∑ p, ‖z p‖ ^ 2 ≤ exp (totalCost m stack coeff source branch penalty c) := by
  let a := (branch - penalty) / 2 + ((source + ∑ j ∈ range m, c j) / 2)
  have ht (p t) : ‖v p t‖ ≤ exp a := by
    rw [show a = _ + _ from rfl, exp_add]
    exact (hout p t).trans (mul_le_mul_of_nonneg_left
      (chain_norm _ _ _ (hin p t) (he p t)) (exp_pos _).le)
  have hs (p) : ‖z p‖ ≤ exp (coeff / 2 + a) := by
    rw [hz, exp_add]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (hα p) (exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun t _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ht p t) (norm_nonneg _)
  apply (sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hs p) 2).trans
  rw [sum_const, card_univ, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq
  rw [← exp_nat_mul, ← exp_add, totalCost]
  congr 1
  unfold a
  push_cast
  ring

/-- The exact logarithmic budget used in the determinant. -/
def columnCost (m : ℕ) (stack coeff source branch penalty : ℝ)
    (edges : ℕ → Edge S I) (σ : S) : ℝ :=
  totalCost m stack coeff source branch penalty (fun j => (edges j).cost σ)

omit [Fintype S] [Nonempty S] in
/-- A choice of `B` usable directly in `ImageColumns.columns`. The
identity of squared norms identifies the Hilbert vector with the stack
of evaluated values. -/
theorem stacked_column_bound {P T V J : Type*} [Fintype P] [Fintype T] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℕ} {stack coeff source branch penalty : ℝ}
    (m : ℕ) (edges : ℕ → Edge S I) (σ : S) (A : Matrix J (Fin r) ℂ) (i : Fin r)
    (z : P → V) (α : P → T → ℂ) (v : P → T → V) (x : P → T → ℕ → ℝ)
    (hstack : ‖hilbertColumns A i‖ ^ 2 = ∑ p, ‖z p‖ ^ 2)
    (hz : ∀ p, z p = ∑ t, α p t • v p t)
    (hp : (Fintype.card P : ℝ) ≤ exp stack)
    (hα : ∀ p, ∑ t, ‖α p t‖ ≤ exp (coeff / 2))
    (hin : ∀ p t, x p t 0 ≤ exp (source / 2))
    (he : ∀ p t j, j < m → x p t (j + 1) ≤ exp ((edges j).cost σ / 2) * x p t j)
    (hout : ∀ p t, ‖v p t‖ ≤ exp ((branch - penalty) / 2) * x p t m) :
    ‖hilbertColumns A i‖ ^ 2 ≤ exp (columnCost m stack coeff source branch penalty edges σ) := by
  rw [hstack]
  exact stack_norm m (fun j => (edges j).cost σ) z α v x hz hp hα hin he hout

/-- Mean over all embeddings. The main term contains only the common
height on the long marks, although every place has its own scale. -/
theorem mean_columnCost [DecidableEq I] {m a : ℕ} {stack coeff source branch penalty v : ℝ}
    (edges : ℕ → Edge S I) (marks : Finset I)
    (he : ∀ j < m, (edges j).Bounds marks a v) :
    mean (columnCost m stack coeff source branch penalty edges) ≤
      m * (marks.card : ℝ) * (log a.factorial + a * v) - penalty +
        (stack + coeff + source + branch + ∑ j ∈ range m, (edges j).error) := by
  unfold columnCost totalCost
  rw [mean_add, mean_const, mean_sum]
  have hs := sum_le_sum (s := range m) (fun j hj => Edge.mean_cost (he j (mem_range.mp hj)))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  linarith

variable {K J L : Type*} [Field K] [NumberField K] [Fintype J] [Fintype L] {r : ℕ}
    {w : ImageWindow} {β : ℕ → ℕ → ℝ}

/-- Supply the complex estimate of `ImageColumns.bounds` from the
pointwise budgets used for the actual evaluated columns. -/
theorem complex_bound [DecidableEq I] (d : ImageColumns w β K J L r)
    {m : ℕ} {stack coeff source branch H D : ℝ} (edges : ℕ → Edge (K →+* ℂ) I)
    (marks : Finset I) (hm : w.m = m) (hA : w.A = marks.card)
    (he : ∀ j < m, (edges j).Bounds marks w.a (log w.M + (2 * H + log (w.rd / D))))
    (hb : ∀ σ, d.B σ ≤ columnCost m stack coeff source branch
      (w.A * w.a * log w.N) edges σ)
    (herr : stack + coeff + source + branch + ∑ j ∈ range m, (edges j).error ≤ w.archError) :
    w.arch ≤ w.m * w.A * (log w.a.factorial + w.a *
      (log w.M + (2 * H + log (w.rd / D)))) - w.A * w.a * log w.N + w.archError := by
  have h := (mean_mono hb).trans (mean_columnCost edges marks he)
  rw [mean, Embeddings.card, ← d.arch, ← hA, ← hm] at h
  exact h.trans (add_le_add le_rfl herr)

end Colmez.Arch
