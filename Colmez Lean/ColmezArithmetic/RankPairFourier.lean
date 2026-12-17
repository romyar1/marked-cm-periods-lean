import ColmezArithmetic.RankPointFourier
import ColmezArithmetic.RankResidueCount

/-!
# Local integral expansion of the evaluated finite tensors

The only expansion required here is the evaluation on a pair of
translated vacua, before Fourier inversion. Each of the two moved
point indicators uses its own pair of rank twists. The resulting
coefficients have denominator dividing the fourth power of the
terminal residue matrix count and mass at most one under every
complex embedding.
-/
noncomputable section
open New New.Seesaw New.Exchange New.Space Fintype New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (ev : G.Evaluation) (j : ℕ) {T : Type} [Fintype T] (v : T → s.PairData j) (c : ℂ)

def VacuumExpansion : Prop :=
  ∀ (b : G.Frequencies (2*j)) (b' : G.Frequencies (2*j+1)),
    ∃ p : T → ℂ, (∀ t, IsIntegral ℤ ((card (s.characters hx l hc).𝔪.ResidueRing : ℂ) ^
      ((card (Rows x (2*j)) + card (Rows x (2*j+2))) * card (Rows x (2*j+1))) * p t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (p t)‖ ≤ 1) ∧
      ev j (arrowProduct (G.shiftedVacuum (2*j) b) (G.shiftedVacuum (2*j+1) b')) =
        c • ∑ t, p t • v t

private theorem rank_bound (r : ℕ) (hr : r ≤ m x) : card (Rows x r) ≤ card (Rows x (m x)) := by
  simp only [Rows,card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _

set_option maxHeartbeats 1200000 in
theorem expansion_of_vacua (hj : 2*(j+1) ≤ m x) (h : G.VacuumExpansion ev j v c)
    (u : G.ResidueTuples) :
    ∃ q : T → ℂ, (∀ t, IsIntegral ℤ
      (((((l.p₀ * l.p₁) ^ s.f) ^ (rankMax x ^ 2) : ℕ) : ℂ)^4 * q t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (q t)‖ ≤ 1) ∧
      G.evaluated ev (G.classes u) j = c • ∑ t, q t • v t := by
  obtain ⟨a,ha,hma,ea⟩ := G.movedPoint_fourier u (2*j)
  obtain ⟨b,hb,hmb,eb⟩ := G.movedPoint_fourier u (2*j+1)
  let P := fun r s' ↦ ev j (arrowProduct (G.shiftedVacuum (2*j) r) (G.shiftedVacuum (2*j+1) s'))
  have hxy (r) := combine_translates (x := fun k ↦ P r k) b v c hb (fun σ ↦ (hmb σ).le) (h r)
  obtain ⟨q,hq,hm,he⟩ := combine_translates (x := fun r ↦ ∑ k, b k • P r k)
    a v c ha (fun σ ↦ (hma σ).le) hxy
  refine ⟨q,?_,hm,?_⟩
  · intro t
    rw [← s.residue_card hx l hc, Nat.cast_pow, ← pow_mul]
    have hn := pair_degree_cost (G.lower_rank_bound (2*j) (by omega))
      (G.lower_rank_bound (2*j+1) (by omega)) (G.lower_rank_bound (2*j+2) (by omega))
      (rank_bound (x := x) (2*j) (by omega)) (rank_bound (x := x) (2*j+1) (by omega))
      (rank_bound (x := x) (2*j+2) (by omega))
    rw [show rankMax x = card (Rows x (m x)) from (Fintype.card_fin _).symm]
    exact enlarge_denominator hn (hq t)
  rw [evaluated, ea, eb, ← he]
  simp only [map_sum, map_smul, sum_apply, _root_.smul_apply,
    Finset.smul_sum, smul_smul,P]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end Colmez.ChosenBottom.Stage.GradedRow
