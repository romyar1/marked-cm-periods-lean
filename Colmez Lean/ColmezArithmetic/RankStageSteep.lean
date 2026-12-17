import ColmezArithmetic.RankStageSizes
import ColmezArithmetic.RankStageRelabel
import ColmezArithmetic.RankSteep

/-!
# The marked stage satisfies the steepness test

The ordering of the initial coordinates gives one splitting at all
real places. The corrected weights use the exact interval with
B = o + H and the doubled parameters are bounded by 3a.
-/

noncomputable section
open New New.DiscreteSeries NumberField SharedLean.CM
open scoped Classical

namespace Colmez
namespace RankChain

theorem steep_length {ι X : Type} [Fintype ι] {ε : ι → ℤˣ} {l : HCParam ε}
    {m n : ℕ} {B : ℝ} {a : X ⊕ Fin m ≃ ι}
    (h : IsSteep l B a) (hn : n = m) :
    IsSteep l B ((Equiv.sumCongr (Equiv.refl X) (finCongr hn)).trans a) := by
  subst n
  have he : Equiv.sumCongr (Equiv.refl X) (finCongr (rfl : m = m)) = Equiv.refl _ := by
    ext i
    cases i <;> rfl
  rw [he, Equiv.refl_trans]
  exact h

end RankChain

namespace ChosenBottom.Stage
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) [WeilData s.L]
    (Y : s.Lower) (ha : ArchSize a.Q x) (F : s.InitialGrading l Y)

omit [WeilData s.L] in
theorem filling_length : 2 * (s.initialShape hx).ϱ + 2 = m x := by
  have := s.initial_shape_length hx
  have := m_pos x
  omega

def steepIndex : Fin (k x-1) ⊕ Fin (2 * (s.initialShape hx).ϱ + 2) ≃
    (s.initialShape hx).BesselIndex :=
  (Equiv.sumCongr (Equiv.refl _) (finCongr (s.filling_length hx))).trans
    (s.initialIndex hx l Y F).symm

include ha

theorem filling_steep (v : InfinitePlace s.L) :
    IsSteep (s.fillingParam hx l Y F v) (↑(o a.Q x + R x ^ 8) : ℝ)
      (s.steepIndex hx l Y F) := by
  have hg := ((s.lower_matches hx Y ha).horiz 0 0 (m_pos x) v).hasGap_left
  have hm := even_iff_two_dvd.mpr ⟨_, (half_edges hx).1.symm⟩
  have h₀ : (2 * m x) * R x ^ 8 + (k x - 1 + m x) ≤ 2 * o a.Q x := by
    rw [lower_rank hx]
    have hs := ha.string_room
    rw [mul_assoc] at hs ⊢
    omega
  have h₁ := steep_initial (k := k x) (m := m x) (o := o a.Q x) (H := R x ^ 8)
    hg ha.lower_offset hm (by rw [lower_rank hx]; exact ha.string_spacing) h₀
  have h₂ := steep_move h₁ (s.initialIndex hx l Y F).symm
  exact steep_length h₂ (s.filling_length hx)

theorem filling_abs (v : InfinitePlace s.L) (i : (s.initialShape hx).BesselIndex) :
    |s.fillingParam hx l Y F v i| ≤ (↑(3 * Scales.a a.Q x) : ℤ) := by
  have hB := ha.string_room
  have ho := ArchSize.short_le_weight (Q := a.Q) (x := x)
  have hk := ha.lower_offset
  change |(initial (o a.Q x) (R x ^ 8) : Start (k x) (m x) → ℤ) (s.initialIndex hx l Y F i)| ≤ _
  rw [abs_le]
  cases s.initialIndex hx l Y F i with
  | inl j =>
    rw [initial]
    omega
  | inr j =>
    have hm := Nat.mul_le_mul_right (R x ^ 8) (show 2 * j.val + 2 ≤ 2 * m x by omega)
    rw [mul_assoc 4] at hB
    rw [mul_assoc 2] at hm
    rw [initial]
    omega

end ChosenBottom.Stage
end Colmez
