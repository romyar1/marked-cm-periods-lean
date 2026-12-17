import ColmezArithmetic.LocalFamily
import Colmez.EvaluationWindow

/-!
# The integral gauge on a chain of varying weights

The term index simultaneously includes class tuples, intermediate
coordinates, and the expansion of a jointly invariant tensor. The
local family can have different ranks and weights at every edge.
-/

noncomputable section
namespace Colmez.Local

open Finset Fintype
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {w : ImageWindow} {p : Nat.Primes} {z : PadicAlgCl p.val}

/-- Actual finite expansion of a coordinate. All edge entries are
integral combinations of jets over the completed algebraic closure. -/
structure Chain (w : ImageWindow) (p : Nat.Primes) (z : PadicAlgCl p.val) where
  I : Type
  [places : Fintype I]
  [dec : DecidableEq I]
  length : ℕ
  edges : w.m = length
  L : Fin length → Family I p.val
  T : Type
  terms : Finset T
  coeff : T → PadicAlgCl p.val
  entry : T → Fin length → PadicAlgCl p.val
  integral_coeff : ∀ t ∈ terms, ‖coeff t‖ ≤ 1
  jets : ∀ t ∈ terms, ∀ e, (L e).Represents (entry t e)
  expansion : z = ∑ t ∈ terms, coeff t * ∏ e, entry t e

namespace Chain

attribute [instance] places dec

variable (d : Chain w p z)

/-- No digit error above the cutoff, including the auxiliary primes. -/
theorem integral (ho : ∀ e, (d.L e).Ordinary) : ‖z‖ ≤ 1 := by
  rw [d.expansion]
  simpa using ultra_chain_le d.terms d.coeff d.entry zero_le_one d.integral_coeff
    (fun t ht e => (d.jets t ht e).integral (ho e))

/-- The exit data selecting the savings below the cutoff. A target
which is itself marked forces the exceptional progression. Such a
target incurs no short-column hypothesis. -/
structure Good (b : ℕ → ℝ) (err : ℝ) where
  k : ℕ
  H : ℕ
  J : ℝ
  B : ℝ
  hk : 2 ≤ k
  hH : 1 ≤ H
  hJ : 0 ≤ J
  hB : 0 ≤ B
  hY : 0 < w.Y
  marks : Finset d.I
  size : w.A = marks.card
  S : Finset ℕ
  exit : ℕ → Prop
  [decExit : DecidablePred exit]
  indicator : b = fun l => if exit l then 1 else 0
  select : ∀ l, l ∈ S ↔ 0 < l ∧ exit l ∧ p.val ^ l < w.Y
  target : d.I → ℕ → d.I
  exits : d.I → Finset ℕ
  included : ∀ i ∈ marks, S ⊆ exits i
  collision : ∀ i ∈ marks, ∀ l ∈ S, target i l ∈ marks → 2 ^ k ∣ p.val ^ l + 1
  short : ∀ e, ∀ i ∈ marks, ∀ l ∈ S, target i l ∉ marks →
    (d.L e).cost (target i l) ≤ w.a / (w.Y : ℝ) + J
  geometric : ∀ h : ∀ i ∈ marks, ∀ l ∈ S, target i l ∉ marks,
    ∀ e, (d.L e).Good ⟨marks, S, target, exits, included, h⟩ H w.a B
  budget : w.m * goodPrimeError (2 ^ k) w.Y H w.A w.a J B p.val ≤ err

attribute [instance] Good.decExit

variable {d} {b : ℕ → ℝ} {err : ℝ}

theorem Good.estimate (g : d.Good b err) (ho : ∀ e, (d.L e).Ordinary) : EntryEstimate w p b err z := by
  let C := fun e i l => if g.target i l ∈ g.marks then 0 else (d.L e).cost (g.target i l)
  have hc : ∀ e, ∀ i ∈ g.marks, ∀ l ∈ g.S, C e i l ≤ w.a / (w.Y : ℝ) + g.J := by
    intro e i hi l hl
    unfold C
    split
    · exact add_nonneg (by positivity) g.hJ
    · exact g.short e i hi l hl ‹_›
  have he := EntryEstimate.of_schur (w := w) (p := p) d.edges g.hY g.hk g.hH g.hJ g.hB
    g.marks g.size g.exit g.S g.select (fun i l => g.target i l ∈ g.marks)
    C hc g.collision d.terms d.coeff d.entry d.integral_coeff
    (fun t ht e => (d.jets t ht e).integral (ho e)) (by
      intro h t ht e hn
      have hs := (d.jets t ht e).saving (g.geometric h e) hn
      convert hs using 2
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l hl => ?_
      simp [C, h i hi l hl])
  rw [d.expansion, g.indicator]
  unfold EntryEstimate at he ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at he
    have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_le
    apply he.trans (Real.rpow_le_rpow_of_exponent_le hp _)
    exact neg_le_neg (sub_le_sub le_rfl g.budget)
  · rename_i h
    simpa [h] using he

/-- Input for one nonfixed, nonterminal entry. Only the ordinary
differential ring is needed if the prime lies above the cutoff. -/
def Regular (w : ImageWindow) (p : Nat.Primes) (b : ℕ → ℝ) (err : ℝ)
    (z : PadicAlgCl p.val) : Prop :=
  ∃ d : Chain w p z, (∀ e, (d.L e).Ordinary) ∧ (p.val ≤ w.Y → Nonempty (d.Good b err))

theorem Regular.estimate (h : Regular w p b err z) : EntryEstimate w p b err z := by
  obtain ⟨d, ho, hd⟩ := h
  by_cases hp : p.val ≤ w.Y
  · exact (hd hp).some.estimate ho
  · simpa [EntryEstimate, hp] using d.integral ho

end Chain
end Colmez.Local
