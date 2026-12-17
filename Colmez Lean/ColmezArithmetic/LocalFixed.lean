import ColmezArithmetic.LocalRescale
import ColmezArithmetic.LocalChain

/-!
# The fixed-prime estimate

On the long places the full exit series dominates its truncated
version. On all other places the extra frame scale costs at most
c per box. The ordinary derivative-ring hypothesis is not used here.
-/

noncomputable section
namespace Colmez.Local

open New Finset Fintype

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [hp : Fact p.Prime]
    {H B a N : ℕ} {c W T : ℝ} {κ : I → ℕ → ℕ} {marks : Finset I}

/-- Use the geometric scales once per box. The weight at a long
mark may contain additional short columns. -/
theorem fixed_multiplier (t : I → ℂ_[p]) (hc : 0 ≤ c) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (ht : ∀ i, (p : ℝ) ^ ((if i ∈ marks then T else -c) - 1 / (p - 1 : ℝ)) ≤ ‖t i‖)
    (hlong : ∀ i ∈ marks, a ≤ count κ N i)
    (hshort : ∀ i ∉ marks, (count κ N i : ℝ) ≤ W) :
    (p : ℝ) ^ (marks.card * (a : ℝ) * T - c * card I * W - boxes κ N / (p - 1 : ℝ)) ≤
      ‖∏ i, t i ^ count κ N i‖ := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  let R := fun i => (if i ∈ marks then T else -c) - 1 / (p - 1 : ℝ)
  have hg (i : I) : (if i ∈ marks then (a : ℝ) * T else 0) - c * W -
      count κ N i / (p - 1 : ℝ) ≤ R i * count κ N i := by
    unfold R
    by_cases hi : i ∈ marks
    · simp only [hi, ↓reduceIte, div_eq_mul_inv]
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hlong i hi)) hT
      linarith [mul_nonneg hc hW]
    · simp only [hi, ↓reduceIte, div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_left (hshort i hi) hc]
  have he : (∑ i, if i ∈ marks then (a : ℝ) * T else 0) = marks.card * (a : ℝ) * T := by
    rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_assoc]
  have hs := sum_le_sum (s := univ) (fun i _ => hg i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, he, sum_const, card_univ, nsmul_eq_mul,
    ← Finset.sum_div, ← Nat.cast_sum, show ∑ i, count κ N i = boxes κ N from rfl,
    show (card I : ℝ) * (c * W) = c * card I * W by ring] at hs
  apply (Real.rpow_le_rpow_of_exponent_le hp₁.le hs).trans
  rw [Real.rpow_sum_of_pos hp₀, norm_prod]
  simp only [Real.rpow_mul_natCast hp₀.le, norm_pow]
  gcongr with i
  exact ht i

namespace Family

/-- The fixed-prime data on a single edge. Coefficients after Lie
rescaling need be integral only on the specified truncated disc. -/
def Fixed (L : Family I p) (marks : Finset I) (H B a : ℕ) (c W T : ℝ) : Prop :=
  boxes L.κ (card L.m) ≤ H ∧ card (I × L.m × L.n) ≤ B ∧
  (∀ i ∈ marks, a ≤ count L.κ (card L.m) i) ∧
  (∀ i ∉ marks, (count L.κ (card L.m) i : ℝ) ≤ W) ∧
  ∃ t : I → ℂ_[p], (∀ i, (p : ℝ) ^ ((if i ∈ marks then T else -c) -
    1 / (p - 1 : ℝ)) ≤ ‖t i‖) ∧ ∀ j, MatrixCongruence.IntegralThrough (valRingCp p) H
      ((L.F j).rescale fun x => t x.1)

theorem Represents.fixed {L : Family I p} {z : PadicAlgCl p} (hz : L.Represents z)
    (hg : L.Fixed marks H B a c W T) (hc : 0 ≤ c) (hW : 0 ≤ W) (hT : 0 ≤ T) :
    ‖z‖ ≤ (p : ℝ) ^ (-(marks.card * (a : ℝ) * T -
      (c * card I * W + B * (1 + Real.logb p H)))) := by
  obtain ⟨hℓ, hB, hl, hs, t, ht, hF⟩ := hg
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hm := fixed_multiplier t hc hW hT ht hl hs
  refine hz.bound (by positivity) fun j r s => ?_
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp₀ (marks.card * (a : ℝ) * T - c * card I * W - boxes L.κ (card L.m) / (p - 1 : ℝ)))
  apply (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
  rw [← norm_mul, ← Real.rpow_add hp₀]
  apply (fixed_jet L.fits t (L.F j) hℓ hB (hF j) r s).trans_eq
  congr 1
  ring

end Family
end Colmez.Local
