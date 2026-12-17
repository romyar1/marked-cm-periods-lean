import ColmezArithmetic.RankFillingWindow
import ColmezArithmetic.RankFillingReal
import ColmezArithmetic.RankFillingClasses

/-!
# Error and conductor tests for the admissibility theorem

These estimates use the actual selected primes and the actual
number of archimedean places. The inverse-integral different
defect contributes within the stated budget at every large stage.
-/
noncomputable section
open NumberField New SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [W : WeilData s.L]
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)
    (hr : a.SkewRoom x) (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))

local notation "D₀" => s.fillingData hx l hc h B
local notation "𝔰" => s.initialShape hx

theorem fillingData_terminal : ((D₀).N : ℝ) ≤ (D₀).b ^ (60 * (𝔰).n) :=
  l.terminal_upper a.Q_pos h.toArchSize (s.filling_root_le h) (s.shape_n hx)

theorem fillingData_error :
    (((𝔰).r - (𝔰).k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ (𝔰).ϱ) +
      2 * (s.f * (2 / ((D₀).N : ℝ))) ≤ 2 * (D₀).b⁻¹ ^ 9 / ((D₀).b⁻¹ ^ 9 + 2) := by
  apply mass_error (D₀).one_le_b _ _ (l.terminal_ten a.Q_pos)
    (h.toFillingSize.ten_power a.Q_pos (s.filling_length hx))
  · exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _))
      (by norm_num)) (B s.w).eight_mul_rank_le
  · rw [s.fillingData_b]
    exact_mod_cast h.toFillingSize.f_thousand (s.filling_degree h hc)

include hr hj in
theorem fillingData_denominator (hi : (W.α)⁻¹.val ∈ Ô s.L) :
    genIndex (D₀).defectDen.val ≤ (D₀).b ^ (48 * s.f) :=
  (D₀).defectDenNorm_le_of_inv_mem_Ô (s.fillingData_defect hx l hc h B hi)
    (fun v ↦ (s.fillingData_real hx l hc h B hr hj v).2.1)

theorem fillingData_index_le : (((D₀).N ^ (𝔰).k - 1 : ℕ) : ℝ) ^ s.f ≤
    ((D₀).latticeStabilizer.comap (D₀).inclHFin).relIndex (stdLevel s.L (𝔰).κ) := by
  rw [s.fillingData_index hx l hc h B, Nat.cast_pow]
  exact le_rfl

end Colmez.ChosenBottom.Stage
