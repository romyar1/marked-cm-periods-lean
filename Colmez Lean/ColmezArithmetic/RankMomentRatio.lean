import ColmezArithmetic.RankMomentDegree
import ColmezArithmetic.RankMomentFormula
import ColmezArithmetic.RankMomentInput
import ColmezArithmetic.RankMomentStage
import ColmezArithmetic.RankMomentWindow

/-!
# The ratio of the two moments for the marked filling

This is the two-sided estimate of the ratio lemma. The systems at
infinity need only have the prescribed discrete series type.
No admissibility or moment bound is assumed.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical

namespace Colmez.ChosenBottom.Stage
open Scales RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)
    (hB : s.RealType hx l Y F B)

local notation "D₀" => s.fillingData hx l hc h B

include hB

set_option maxHeartbeats 700000 in
theorem fillingData_moments :
    (D₀).mainSecondMoment / (D₀).identitySecondMoment ∈
      Set.Icc ((D₀).b ^ (11 * ((s.initialShape hx).k * s.f)))
        (((D₀).M / (D₀).b ^ 6) ^ ((s.initialShape hx).k * s.f)) := by
  have hk := (k_bounds (by omega : 4 ≤ x)).1
  have he := lower_rank hx
  have hm := m_pos x
  have hf : 0 < s.f := (T_pos x).trans_le (s.marks hc).2.1
  rw [s.fillingData_ratio hx l hc h Y F B hB, s.fillingData_b, s.fillingData_M, s.shape_k hx]
  exact moment_window hf (by omega : 0 < k x) (by omega : k x ≤ R x)
    (s.filling_length hx) h.toFillingSize.log_large h.toFillingSize.rank_room rfl
    (Nat.cast_pos.mpr (b_pos a.Q_pos x)) (Nat.cast_pos.mpr (Nat.mul_pos l.first.prime.pos l.second.prime.pos))
    (by exact_mod_cast l.terminal.prime.two_le) (Nat.cast_pos.mpr (s.input_count_pos hx))
    (mass_pos s.L (k x)) (mass_pos s.L (R x)) (D₀).besselDegree_pos
    l.product_log (s.moment_terminal l h) (s.moment_mass hx hc h)
    (s.fillingData_degree_error hx l hc h Y F B hB) (s.input_factorial_log hx h)

end Colmez.ChosenBottom.Stage
