import ColmezArithmetic.RankResidueSize
import ColmezArithmetic.RankCompactTuples

/-!
# Counting the genuine finite tuples in the seesaw

There are exactly as many summands as the product of all intermediate
residue general linear groups. Each factor is at most the matrix count
at the final upper rank. Thus the exponent is the actual number of
intermediate positions and the initial point contributes no factor.
-/
noncomputable section
open New Fintype Matrix New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)

theorem cutRows_iff (i : ℕ) : i ∈ G.cutRows ↔ 0 < i ∧ i < m x := by
  rw [cutRows, List.mem_toFinset, List.mem_range'_1]
  have := G.length_eq
  omega

theorem card_cutRows : G.cutRows.card = m x - 1 := by
  rw [cutRows, List.toFinset_card_of_nodup (List.nodup_range' 1 (by decide)), List.length_range']
  rfl

theorem lower_rank_bound (i : ℕ) (hi : i ≤ m x) :
    card (G.analytic.Y i) ≤ card (Rows x (m x)) := by
  change card (RowIndex x i) ≤ card (Rows x (m x))
  rw [column_card,start_card]
  simp only [Rows,card_fin,Nat.mul_add,Nat.mul_one]
  have := Nat.mul_le_mul_right (Scales.t x) hi
  omega

theorem residue_count (i : ℕ) (hi : i ≤ m x) :
    card (GL (G.analytic.Y i) (s.characters hx l hc).𝔪.ResidueRing) ≤
      ((l.p₀ * l.p₁) ^ s.f) ^ (card (Rows x (m x)) ^ 2) := by
  refine card_general_linear.trans ?_
  rw [← s.residue_card hx l hc]
  exact Nat.pow_le_pow_right Fintype.card_pos (Nat.pow_le_pow_left (G.lower_rank_bound i hi) 2)

theorem card_residueTuples :
    card G.ResidueTuples ≤ (((l.p₀ * l.p₁) ^ s.f) ^ (card (Rows x (m x)) ^ 2)) ^ (m x-1) := by
  unfold ResidueTuples
  rw [Fintype.card_pi]
  refine (Finset.prod_le_pow_card _ _ _ (fun i _ ↦ G.residue_count i.val
    ((G.cutRows_iff i.val).mp i.property).2.le)).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_coe,G.card_cutRows]

end Colmez.ChosenBottom.Stage.GradedRow
