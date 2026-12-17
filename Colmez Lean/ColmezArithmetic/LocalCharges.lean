import ColmezArithmetic.LocalDirections

/-!
# Counting the kept exits and the target column charges

The regrouping here accounts for collisions of arbitrarily many exits
at one target. The height-one directions at a marked place contribute
one copy of the kept mass for each long column.
-/

noncomputable section
namespace Colmez.Local

open New Finset Fintype

variable {I m : Type} [Fintype I] [DecidableEq I] [Fintype m]

/-- Number of columns below the output rank, including all short heights. -/
def columns (κ : I → ℕ → ℕ) (N : ℕ) (i : I) : ℕ :=
  ∑ h : Fin N, κ i h

namespace ExitPlan

variable (P : ExitPlan I) (κ : I → ℕ → ℕ) (N p a : ℕ)

/-- The exact exit contribution before the digit error. -/
def gain : ℝ := ∑ i ∈ P.marks, ∑ l ∈ P.S,
  ((a : ℝ) * (p : ℝ)⁻¹ ^ l - columns κ N (P.target i l))

def credit (i : I) (h : ℕ) : ℝ :=
  if i ∈ P.marks ∧ h = 1 then mass p P.S else 0

omit [Fintype I] in
theorem credit_eq (i : I) (h : ℕ) :
    P.credit p i h = (mass p (P.exits i) - mass p (P.discard i h)) * h := by
  unfold credit discard
  split
  · rename_i hh
    have he := sum_sdiff (P.included i hh.1) (f := fun l => (p : ℝ)⁻¹ ^ l)
    rw [hh.2, Nat.cast_one, mul_one]
    unfold mass
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he))
  · simp

theorem sum_credit (hN : 1 < N) (ha : ∀ i ∈ P.marks, κ i 1 = a) :
    (∑ i, ∑ h : Fin N, P.credit p i h * κ i h) =
      ∑ _i ∈ P.marks, ∑ l ∈ P.S, (a : ℝ) * (p : ℝ)⁻¹ ^ l := by
  rw [← sum_subset (subset_univ P.marks) (by
    intro i _ hi
    simp [credit, hi])]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (⟨1, hN⟩ : Fin N)]
  · simp [credit, hi, ha i hi, Finset.mul_sum, mass, mul_comm]
  · intro h _ hn
    have hd : h.val ≠ 1 := fun he => hn (Fin.ext he)
    simp [credit, hd]
  · simp

theorem sum_debit :
    (∑ i, ∑ h : Fin N, ((P.requests i).card : ℝ) * κ i h) =
      ∑ i ∈ P.marks, ∑ l ∈ P.S, (columns κ N (P.target i l) : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, sum_product, requests, columns, Nat.cast_sum,
    ← Finset.mul_sum] using sum_fiberwise' (P.marks ×ˢ P.S)
    (fun e => P.target e.1 e.2) (fun i => (columns κ N i : ℝ))

/-- The common valuation threshold on the product of changes of list. -/
theorem charges (hN : 1 < N) (ha : ∀ i ∈ P.marks, κ i 1 = a) :
    (∑ i, ∑ h : Fin N, (P.credit p i h - h.val / (p - 1 : ℝ) -
      (P.requests i).card) * κ i h) =
      P.gain κ N p a - boxes κ N / (p - 1 : ℝ) := by
  have hbox : (∑ i, ∑ h : Fin N, h.val / (p - 1 : ℝ) * κ i h) =
      boxes κ N / (p - 1 : ℝ) := by
    simp only [boxes, sum_range, Nat.cast_sum, Nat.cast_mul, div_mul_eq_mul_div, sum_div]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [P.sum_credit κ N p a hN ha, hbox, P.sum_debit κ N, sub_right_comm]
  simp only [gain, Finset.sum_sub_distrib]

end ExitPlan
end Colmez.Local
