import SharedLean.CM.Average
import Colmez.Criterion

/-! The Faltings corollary and the normalization of the average in §2.3.
The geometric period identity (Colmez II.2.10(ii)) and the Yuan–Zhang
average remain explicit hypotheses. -/

noncomputable section
open scoped Classical
open Finset SharedLean.CM
namespace Colmez
variable {G : Type*} [Group G] [Fintype G] (c : Conjugation G)

/-- Corollary 1.2 for arbitrary actions on the embeddings, once the period
formula and the relation between periods and stable height are supplied. -/
theorem height_of_period {X : Type*} [Fintype X] [MulAction G X]
    (S : Set X) (hS : ∀ x, c.val • x ∈ S ↔ x ∉ S)
    (P Z μ : Functional G) (hper : PeriodFormula c P Z)
    (h : ℂ) (hcol : h = -P (total S) - μ (total S) / 2) :
    h = -Z (total S) - μ (total S) / 2 := by
  rw [hcol, hper _ (total_class S) (total_balanced c S hS), dual_total]

/-- The unnormalized sum of the total errors in terms of the Yuan–Zhang
heights. The metric adjustment is g log(2π)/2 per type. -/
theorem averageZero_of_height (P Z μ : Functional G) (hμ : μ 1 = 0)
    (h : c.CMType → ℂ)
    (hcol : ∀ S : c.CMType, h S - genus G * Z 1 / 2 =
      -P (total S.val) - μ (total S.val) / 2)
    (hyz : (∑ S, h S) / (Fintype.card c.CMType : ℂ) =
      -Z (quadraticInd c) / 2 - μ (quadraticInd c) / 4) :
    AverageZero c (discrepancy P Z) := by
  let _ := c.type_exists
  have hn : (Fintype.card c.CMType : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  replace hyz := (div_eq_iff hn).mp hyz
  have hterm (S : c.CMType) : discrepancy P Z (total S.val) =
      Z (total S.val) + h S - genus G * Z 1 / 2 + μ (total S.val) / 2 := by
    change Z (dual (total S.val)) - P (total S.val) = _
    rw [dual_total]
    linear_combination -(hcol S)
  unfold AverageZero
  simp only [hterm, sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← map_sum,
    sum_total, map_smul, map_add, hμ, smul_eq_mul, sum_const, card_univ, nsmul_eq_mul, hyz]
  ring

/-- Convert the one-sided marked estimate into the full period identity
using the averaged height theorem in the Yuan–Zhang metric. -/
theorem period_of_average_height (P Z μ : Functional G) (h1 : P 1 = Z 1) (hμ : μ 1 = 0)
    (h : c.CMType → ℂ)
    (hcol : ∀ S : c.CMType, h S - genus G * Z 1 / 2 =
      -P (total S.val) - μ (total S.val) / 2)
    (hyz : (∑ S, h S) / (Fintype.card c.CMType : ℂ) =
      -Z (quadraticInd c) / 2 - μ (quadraticInd c) / 4)
    (hs : OneSign c (discrepancy P Z)) : PeriodFormula c P Z :=
  (period_iff_oneSign c P Z h1 (averageZero_of_height c P Z μ hμ h hcol hyz)).mpr hs

end Colmez
