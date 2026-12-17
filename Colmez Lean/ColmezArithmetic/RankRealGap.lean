import ColmezArithmetic.RankSteepHead
import ColmezArithmetic.RankStageRelabel

/-!
# The seventh-power excess at every real place

A single auxiliary coordinate suffices when testing the initial
list. The resulting gap is larger than the cubic discrete-series
threshold plus the required seventh power.
-/

noncomputable section
open New NumberField SharedLean.CM Fintype
open scoped Classical

namespace Colmez
namespace RankChain

theorem start_gap {k m o H g : ℕ} (hk : Even k) (hk' : 2 ≤ k) (hm : Even m)
    (ho : k ≤ 2 * o) (hg : g + 1 < H) : (startParam k m o H).HasGap g := by
  have h := initial_list (M := m) hk ho (show 0 < H by omega)
  have he : listAt (T := Unit) (initial (k := k) (M := m) o H) o H 0 0 =
      (initial o H : Start k m → ℤ) := by
    funext i
    change initial o H i - ↑(0 % 2 : ℕ) = initial o H i
    simp
  have hi := h.hasGap (T := Unit) (start_odd hk hk' hm) (by simp)
    (i := 0) (l := 0) (g := g) (s := startSign k m) (by omega)
    (by simpa using hg) (fun _ _ hne ↦ hne)
  rw [he] at hi
  exact hi

theorem gap_room {r : ℕ} (hr : 10 ≤ r) : 500 * r ^ 3 + r ^ 7 + 1 < r ^ 8 := by
  have h₁ : 500 * r ^ 3 ≤ r ^ 7 := by
    rw [show 7 = 4 + 3 by decide, pow_add]
    exact Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left hr 4; norm_num at this; omega)
  have h₂ : 10 * r ^ 7 ≤ r ^ 8 := by
    rw [show 8 = 7 + 1 by decide, pow_succ' r 7]
    exact Nat.mul_le_mul_right _ hr
  have h₃ : 0 < r ^ 7 := by positivity
  omega

end RankChain

namespace ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) [WeilData s.L]
    (Y : s.Lower) (ha : ArchSize a.Q x) (F : s.InitialGrading l Y)

include ha in
theorem filling_gap (v : InfinitePlace s.L) :
    (s.fillingParam hx l Y F v).HasLargeGap (R x ^ 7) := by
  let e := s.initialIndex hx l Y F
  have hc : card (s.initialShape hx).BesselIndex = R x :=
    (card_congr e).trans ((start_card _ _).trans (lower_rank hx))
  have hlarge := ha.large
  have hr : 10 ≤ R x := (by omega : 10 ≤ x).trans
    ((Nat.le_self_pow (by decide : 5 ≠ 0) x).trans (R_bounds ha.pos).1)
  have hk := (k_bounds (by omega : 4 ≤ x)).1
  have h := start_gap (k := k x) (m := m x)
    (even_iff_two_dvd.mpr ⟨_, (half_ranks hx).1.symm⟩) (by omega)
    (even_iff_two_dvd.mpr ⟨_, (half_edges hx).1.symm⟩) ha.lower_offset (gap_room hr)
  refine ⟨h.injective.comp e.injective, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [card_congr e]
    exact h.parity (e i)
  · unfold gapThreshold
    rw [hc]
    exact h.gap (e i) (e j) hij

end ChosenBottom.Stage
end Colmez
