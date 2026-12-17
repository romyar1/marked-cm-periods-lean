import Colmez.ArchChain
import Colmez.ScalesColumns

/-!
# From local archimedean estimates to evaluated windows

This constructor starts with independent columns, their finite-place
estimates, and an expansion of each complex column in class sums.
The logarithmic column budget, its embedding mean and the total
archimedean error are computed here. The local inequalities refer to
one edge, the short source, the restriction, or the coefficient sums.
-/

noncomputable section
namespace Colmez.Arch

open Finset NumberField Real Filter
open scoped Real Matrix ComplexOrder

local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

/-- Data of a class expansion for one column at one embedding.
The squared norm `sq` is read from the evaluated Gram coordinates.
The index types and the value space can depend on the column. -/
structure Expansion (sq : ℝ) (m : ℕ) (c : ℕ → ℝ)
    (stack coeff source branch penalty : ℝ) where
  P : Type
  T : Type
  V : Type
  [points : Fintype P]
  [terms : Fintype T]
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  z : P → V
  α : P → T → ℂ
  v : P → T → V
  x : P → T → ℕ → ℝ
  squared : sq = ∑ p, ‖z p‖ ^ 2
  expansion : ∀ p, z p = ∑ t, α p t • v p t
  count : (Fintype.card P : ℝ) ≤ exp stack
  coefficients : ∀ p, ∑ t, ‖α p t‖ ≤ exp (coeff / 2)
  short : ∀ p t, x p t 0 ≤ exp (source / 2)
  step : ∀ p t j, j < m → x p t (j + 1) ≤ exp (c j / 2) * x p t j
  restrict : ∀ p t, ‖v p t‖ ≤ exp ((branch - penalty) / 2) * x p t m

attribute [local instance] Expansion.points Expansion.terms Expansion.group Expansion.space

theorem Expansion.bound {sq : ℝ} {m : ℕ} {c : ℕ → ℝ} {stack coeff source branch penalty : ℝ}
    (u : Expansion sq m c stack coeff source branch penalty) :
    sq ≤ exp (totalCost m stack coeff source branch penalty c) := by
  rw [u.squared]
  exact stack_norm m c u.z u.α u.v u.x u.expansion u.count u.coefficients u.short u.step u.restrict

/-- The parameters and the matrix estimates *before* the complex
bounds are available. The two slots `w.arch` and `w.archError` are
ignored and replaced by the values computed below. -/
structure System (H d : ℝ) (β : ℕ → ℕ → ℝ) (Q n x : ℕ) (C : ℝ) where
  w : ImageWindow
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  J : Type
  [rows : Fintype J]
  L : Type
  [coordinates : Fintype L]
  r : ℕ
  c : K →+* K
  invol : Function.Involutive c
  G : Matrix J J K
  V : Matrix J (Fin r) K
  rank_pos : 0 < r
  σ₀ : K →+* ℂ
  conj : ∀ x, σ₀ (c x) = star (σ₀ x)
  pos : (G.map σ₀).PosDef
  independent : Function.Injective (V.map σ₀).mulVec
  T : Matrix L J ℂ
  gram : ∀ σ : K →+* ℂ, G.map σ = Tᴴ * T
  N : Nat.Primes
  aux : ℕ
  terminal_eq : w.N = N.val
  aux_eq : w.M = aux
  above_cutoff : ∀ p : Nat.Primes, p.val ∣ aux ∨ p = N → w.Y < p.val
  frac : ∀ p : Nat.Primes, (K →+* PadicAlgCl p.val) → ℕ → ℝ
  average : ∀ p h, 0 < h → (∑ ι, frac p ι h) / Module.finrank ℚ K = β p.val h
  err : ℕ → ℝ
  finite : w.finite = 2 * ∑ p ∈ Nat.primesLE w.Y,
    (w.scale * exitWeight β p w.Y - err p) * Real.log p
  error : 2 * ∑ p ∈ Nat.primesLE w.Y, err p * Real.log p ≤ w.finiteError
  integral : ∀ (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) i j, ‖ι (G i j)‖ ≤ 1
  localColumns : ∀ p : Nat.Primes, p ≠ N → ∀ ι : K →+* PadicAlgCl p.val,
    ∃ U : Matrix J J K, (U.map c)ᵀ * G * U = G ∧
      (∀ i j, EntryEstimate w p (frac p (ι.comp c)) (err p.val) (ι (c ((U * V) i j)))) ∧
      (∀ i j, EntryEstimate w p (frac p ι) (err p.val) (ι ((U * V) i j)))
  sourceDim : ℕ
  enough : (sourceDim : ℝ) ≤ 2 * r
  f : ℕ
  b : ℕ
  charge : w.charge = w.m * f * b * Real.log N.val
  terminal : TerminalClearing c G V N w.charge (sourceDim * w.charge)
  rank : w.m = Scales.m x
  weight : w.a = Scales.a Q x
  cutoff : w.Y = Scales.Y x
  rectangle : w.o = Scales.o Q x
  logWeight : w.L = Scales.L Q x
  marks : w.A = Scales.A x
  baseWeight : b = Scales.b Q x
  degree : (f : ℝ) ≤ C * Scales.T x
  rd_pos : 0 < w.rd
  root : |log w.rd| ≤ C * log x
  auxiliary : log w.M ∈ Set.Icc (20 * w.L) (22 * w.L)
  level : log w.N ∈ Set.Icc
    (w.m * log w.o + (w.m - 1) * log (w.M * w.rd / (2 * π)) - 15 / 2 * w.L)
    (w.m * log w.o + (w.m - 1) * log (w.M * w.rd / (2 * π)) - 15 / 2 * w.L + √w.L)
  finiteSize : |w.finiteError| ≤ C * (w.scale * ((1 + log w.Y) ^ 2 / Scales.D x) +
    w.m * f * x ^ n * (w.o + w.Y))
  I : Type
  [places : Fintype I]
  [decEq : DecidableEq I]
  long : Finset I
  count : w.A = long.card
  edges : ℕ → Edge (K →+* ℂ) I
  geometry : ∀ j < Scales.m x, (edges j).Bounds long w.a (log w.M + (2 * H + log (w.rd / d)))
  stack : ℝ
  coeff : ℝ
  source : ℝ
  branch : ℝ
  expansion : ∀ (σ : K →+* ℂ) i, Nonempty (Expansion (‖hilbertColumns (T * V.map σ) i‖ ^ 2)
    (Scales.m x) (fun j => (edges j).cost σ) stack coeff source branch (w.A * w.a * log w.N))
  sourceSize : |source| ≤ C * (f * (w.a : ℝ) * log x)
  otherSize : |stack + coeff + branch| ≤ w.m * (C / 2 * (f * (x : ℝ) ^ n * (w.o + 1)))
  edgeSize : ∀ j < Scales.m x, |(edges j).error| ≤ C / 2 * (f * (x : ℝ) ^ n * (w.o + 1))

attribute [local instance] System.field System.numberField System.rows System.coordinates
  System.places System.decEq

namespace System

variable {H d : ℝ} {β : ℕ → ℕ → ℝ} {Q n x : ℕ} {C : ℝ}
    (u : System H d β Q n x C)

def budget := columnCost (Scales.m x) u.stack u.coeff u.source u.branch
    (u.w.A * u.w.a * log u.w.N) u.edges

def allowance := |u.stack + u.coeff + u.branch| + |u.source| +
    ∑ j ∈ range (Scales.m x), |(u.edges j).error|

def window : ImageWindow := { u.w with arch := mean u.budget, archError := u.allowance }

theorem allowance_size : |u.allowance| ≤ C * (u.w.m * u.f * (x : ℝ) ^ n * (u.w.o + 1) +
    u.f * (u.w.a : ℝ) * log x) := by
  unfold allowance
  rw [abs_of_nonneg (by positivity)]
  have he := Finset.sum_le_sum (s := range (Scales.m x)) fun j hj =>
    u.edgeSize j (mem_range.mp hj)
  rw [sum_const, card_range, nsmul_eq_mul, ← u.rank] at he
  exact (add_le_add (add_le_add u.otherSize u.sourceSize) he).trans_eq (by ring)

def columns : ImageColumns u.window β u.K u.J u.L u.r where
  c := u.c
  invol := u.invol
  G := u.G
  V := u.V
  rank_pos := u.rank_pos
  σ₀ := u.σ₀
  conj := u.conj
  pos := u.pos
  independent := u.independent
  T := u.T
  gram := u.gram
  B := u.budget
  columns σ i := (u.expansion σ i).elim fun v => v.bound
  arch := by
    change mean u.budget = _
    rw [mean, Embeddings.card]
  N := u.N
  aux := u.aux
  terminal_eq := u.terminal_eq
  aux_eq := u.aux_eq
  above_cutoff := u.above_cutoff
  frac := u.frac
  average := u.average
  err := u.err
  finite := u.finite
  error := u.error
  integral := u.integral
  localColumns := u.localColumns
  sourceDim := u.sourceDim
  rank := u.enough
  f := u.f
  b := u.b
  charge := u.charge
  terminal := u.terminal

def evaluatedWindow : EvaluatedWindow H d β Q n x C where
  w := u.window
  K := u.K
  J := u.J
  L := u.L
  r := u.r
  columns := u.columns
  rank := u.rank
  weight := u.weight
  cutoff := u.cutoff
  rectangle := u.rectangle
  logWeight := u.logWeight
  marks := u.marks
  baseWeight := u.baseWeight
  degree := u.degree
  rd_pos := u.rd_pos
  root := u.root
  auxiliary := u.auxiliary
  level := u.level
  complexBound := by
    refine complex_bound (stack := u.stack) (coeff := u.coeff) (source := u.source)
      (branch := u.branch) u.columns u.edges u.long u.rank u.count u.geometry (fun _ => le_rfl) ?_
    change _ ≤ u.allowance
    unfold allowance
    apply add_le_add _ (sum_le_sum (fun j _ => le_abs_self _))
    rw [show u.stack + u.coeff + u.source + u.branch =
      u.stack + u.coeff + u.branch + u.source by ring]
    exact add_le_add (le_abs_self _) (le_abs_self _)
  arch := u.allowance_size
  finite := u.finiteSize

end System

/-- For the final reduction, the local systems are needed only at all
sufficiently large integers. -/
def evaluatedWindows {H d : ℝ} {β : ℕ → ℕ → ℝ} {Q n : ℕ} {C : ℝ}
    (hQ : 0 < Q) (hC : 0 ≤ C)
    (u : ∀ᶠ x in atTop, Nonempty (System H d β Q n x C)) : EvaluatedWindows H d β where
  Q := Q
  n := n
  C := C
  hQ := hQ
  hC := hC
  systems := u.mono fun _ v => v.map System.evaluatedWindow

end Colmez.Arch
