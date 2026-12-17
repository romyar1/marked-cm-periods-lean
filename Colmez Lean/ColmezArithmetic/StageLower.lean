import ColmezArithmetic.StageKernels
import ColmezArithmetic.RankLower

/-!
# Injectivity with the prescribed stage parameters

Use the actual auxiliary characters, the alternating tail of length
`m x`, and the separation `Δ x = 2 * R x ^ 8`. The estimate is uniform
in the choice of the initial space and all the intermediate frames.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez
namespace Scales

variable {Q x : ℕ}

theorem lower_rank (hx : 8 ≤ x) : k x - 1 + m x = R x := by
  have hk := (k_bounds (by omega : 4 ≤ x)).1
  unfold k at hk ⊢
  omega

set_option exponentiation.threshold 500 in
theorem ArchSize.lower_offset (h : ArchSize Q x) : k x ≤ 2 * o Q x := by
  have hx := h.large
  have ho := (k_bounds (by omega : 4 ≤ x)).2.trans
    ((Nat.pow_le_pow_right h.pos (by decide : 6 ≤ 400)).trans (h.lower.trans h.short))
  omega

theorem ArchSize.lower_gap (h : ArchSize Q x) :
    500 * (2 * (k x - 1 + m x + m x * Fintype.card (Fin (t x)))) ^ 3 +
      Fintype.card (Fin (t x)) < R x ^ 8 := by
  have hx : 8 ≤ x := le_trans (by decide) h.large
  have hb := rank_bound hx
  have hr := lower_rank hx
  unfold rankMax at hb
  rw [mul_add, mul_one] at hb
  have hm := Nat.le_mul_of_pos_left (t x) (m_pos x)
  rw [Fintype.card_fin]
  calc
    _ ≤ 500 * (2 * x ^ 8) ^ 3 + x ^ 8 := by
      gcongr <;> omega
    _ ≤ 4001 * x ^ 24 := by
      have : x ^ 8 ≤ x ^ 24 := Nat.pow_le_pow_right h.pos (by decide)
      rw [show 500 * (2 * x ^ 8) ^ 3 = 4000 * x ^ 24 by ring]
      omega
    _ ≤ x ^ 2 * x ^ 24 := by
      exact Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_left h.large 2))
    _ < x ^ (5 * 8) := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by omega) (by decide)
    _ ≤ R x ^ 8 := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (R_bounds h.pos).1 8

end Scales

namespace ChosenBottom.Stage
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L]

abbrev Lower := LowerRow s.L (Fin (Scales.t x)) (RankChain.label (k := k x) (M := m x))

def LowerInjective (Y : s.Lower) : Prop :=
  let z := s.characters hx l hc
  let D₀ := marked Y (o a.Q x) (R x ^ 8)
  (∀ i j, i+j ≤ m x → Set.InjOn (forward (D₀.up z.u (o a.Q x) (R x ^ 8)) i j)
    (D₀.level z.𝔪 i)) ∧
  ∃ (κ : InfinitePlace s.L → ℕ → ℕ) (e : InfinitePlace s.L → ℤ)
    (hp : IsHCParam κ e (D₀.param 0 (m x))) (hs : (D₀.space 0 (m x)).IsStd),
    Set.InjOn (D₀.theta z.u (o a.Q x) (R x ^ 8) hp hs) (D₀.level z.𝔪 0)

theorem lower_chain (h : ArchSize a.Q x) (Y : s.Lower) (hs : (Y (m x)).IsStd) :
    s.LowerInjective hx l hc Y := by
  have hk := (k_bounds (by omega : 4 ≤ x)).1
  apply RankChain.lower_chain (s.characters hx l hc).u Y hs _ (by omega) _
    h.lower_offset _ h.lower_gap
  · exact even_iff_two_dvd.mpr ⟨_, (half_ranks hx).1.symm⟩
  · exact even_iff_two_dvd.mpr ⟨_, (half_edges hx).1.symm⟩
  · rw [Fintype.card_fin, lower_rank hx]; rfl

theorem signed_lower_chain (h : ArchSize a.Q x)
    (U : Space s.L (Start (k x) (m x)) (originSign RankChain.label 0)) :
    s.LowerInjective hx l hc (signedRow (Fin (Scales.t x)) U) := by
  apply s.lower_chain hx l hc h
  have hk : Even (k x) := even_iff_two_dvd.mpr ⟨_, (half_ranks hx).1.symm⟩
  have hR := (R_bounds h.pos).1
  have hp : 0 < R x := lt_of_lt_of_le (pow_pos h.pos 5) hR
  exact signedRow_standard _ U (initial_list hk h.lower_offset (pow_pos hp 8)) (m_pos x)

end ChosenBottom.Stage
end Colmez
