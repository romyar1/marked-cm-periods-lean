import ColmezArithmetic.LocalFixed

/-!
# Fixed primes and the cutoff in the integral gauge
-/

noncomputable section
namespace Colmez.Local

open Finset Fintype

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {w : ImageWindow} {p : Nat.Primes} {z : PadicAlgCl p.val}
    {H B : ℕ} {c W err : ℝ} {b : ℕ → ℝ}

theorem exit_nonneg (hb : ∀ l, 0 ≤ b l) (p : Nat.Primes) (Y : ℕ) :
    0 ≤ localExit p Y b := by
  refine tsum_nonneg fun l => ?_
  split
  · exact mul_nonneg (hb _) (le_max_right _ _)
  · exact le_rfl

/-- The complete positive-order series gives the allowance for the
finite window, even at a ramified prime. -/
theorem exit_le_of_sum {Y : ℕ} {T : ℝ} (hY : 1 ≤ Y) (hb : ∀ l, 0 ≤ b l)
    (hs : HasSum (fun l : ℕ => b (l + 1) * (p.val : ℝ)⁻¹ ^ (l + 1)) T) :
    localExit p Y b ≤ T := by
  let f := fun l : ℕ => if 0 < l then b l * (p.val : ℝ)⁻¹ ^ l else 0
  have hf : HasSum f T := by
    have ha : HasSum (fun n => f (n + 1)) T := by simpa [f] using hs
    rw [hasSum_nat_add_iff] at ha
    simpa [show f 0 = 0 by simp [f]] using ha
  rw [localExit, exitWeight_eq_sum _ p.property.one_lt hY]
  apply le_trans _ ((hf.summable.sum_le_tsum (Icc 1 (Nat.log p.val Y)) (fun i _ => by
    unfold f
    split
    · exact mul_nonneg (hb _) (by positivity)
    · exact le_rfl)).trans_eq hf.tsum_eq)
  refine Finset.sum_le_sum fun l hl => ?_
  unfold f
  rw [ite_eq_left (show 0 < l from (mem_Icc.mp hl).1)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (hb _)

namespace Chain

/-- The fixed-prime estimate for a jointly expanded chain. -/
theorem fixed (d : Chain w p z) (marks : Finset d.I) (hm : w.A = marks.card)
    (hp : p.val ≤ w.Y) (hc : 0 ≤ c) (hW : 0 ≤ W) (hb : ∀ l, 0 ≤ b l)
    (hf : ∀ e, (d.L e).Fixed marks H B w.a c W (localExit p w.Y b))
    (he : w.m * (c * card d.I * W + B * (1 + Real.logb p.val H)) ≤ err) :
    EntryEstimate w p b err z := by
  have h₁ : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have h := ultra_chain_rpow_le d.terms d.coeff d.entry (zero_lt_one.trans h₁)
    d.integral_coeff (fun t ht e => (d.jets t ht e).fixed (hf e) hc hW (exit_nonneg hb _ _))
  rw [EntryEstimate, ite_eq_left hp, d.expansion]
  apply h.trans
  apply Real.rpow_le_rpow_of_exponent_le h₁.le
  rw [ImageWindow.scale, ← hm, ← d.edges]
  linarith

end Chain
end Colmez.Local
