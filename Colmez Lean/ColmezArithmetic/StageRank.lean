import ColmezArithmetic.StageBranch
import ColmezArithmetic.StageTerminal
import ColmezArithmetic.SeparationSizeProfile

/-!
# Rank and short input at the chosen levels

The loss in the raw rank inequality leaves at least half the source.
The dimension used here counts the source classes with the actual
multiplicity of each Weyl module.
-/
noncomputable section
open New NumberField SharedLean.CM Finset Real Filter
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l)

attribute [local instance] LevelsData.classes

abbrev indices := s.BasisIndex hx (StdClasses (d.L 0))
def dimension := Fintype.card (s.indices hx l d)

theorem dimension_pos : 0 < s.dimension hx l d := by
  have hk : 1 < Fintype.card (Rows x 0) := by
    rw [row_zero]
    exact lt_of_lt_of_le (by omega) (k_bounds (by omega)).1
  have hn : Fintype.card (Rows x 0) = (s.diagram hx).k :=
    (row_zero (x := x)).trans (half_ranks hx).1.symm
  have hc := Arch.card_source_weight hk (s.diagram hx).a (s.diagram hx).marks
    (κ := (s.diagram hx).input) (fun i j _ hj => (s.diagram hx).source_row i j (hj.trans_eq hn))
  unfold dimension indices BasisIndex
  rw [Fintype.card_prod, hc]
  exact Nat.mul_pos Fintype.card_pos (pow_pos (Nat.choose_pos (by omega)) _)

def fractionKept : ℝ :=
  1 - (s.f : ℝ) / ↑(l.N - 1) - ((b a.Q x : ℝ)⁻¹) ^ 12

set_option exponentiation.threshold 500 in
theorem eventually_half (a : ChosenBottom S ((ω.comp j).comp τ)) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (l : s.Levels), 1 / 2 ≤ s.fractionKept l := by
  filter_upwards [polynomial_data a, archSize a.Q_pos] with x h₀ h s l
  have hx : 4 ≤ x := le_trans (by decide) h.large
  have hy : Y x < l.N := s.level_cutoff l (s.terminal l) (.inr rfl)
  have hN : 4 * s.f ≤ l.N - 1 := by
    apply le_trans (Nat.mul_le_mul hx (h₀.2 s))
    rw [← pow_succ']
    exact ((Nat.pow_le_pow_right h.pos (by decide : 47 ≤ 400)).trans h.lower).trans (by omega)
  have hN' : (s.f : ℝ) / ↑(l.N - 1) ≤ 1 / 4 := by
    have hp : 0 < l.N - 1 := by have := Y_pos x; omega
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast hN
  have hb : 4 ≤ b a.Q x :=
    hx.trans (((Nat.le_self_pow (by decide : 400 ≠ 0) x).trans h.lower).trans
      (Nat.le_of_dvd (b_pos a.Q_pos x) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)))
  have hb' : 4 ≤ (b a.Q x : ℝ) := by exact_mod_cast hb
  have he : ((b a.Q x : ℝ)⁻¹) ^ 12 ≤ 1 / 4 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hb'.trans (le_self_pow₀ (by linarith) (by decide)))
  unfold fractionKept
  linarith

theorem enough_columns (hf : 1 / 2 ≤ s.fractionKept l) {r : ℕ}
    (hr : s.fractionKept l * s.dimension hx l d ≤ (r : ℝ)) :
    0 < r ∧ (s.dimension hx l d : ℝ) ≤ 2 * r := by
  have h := (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans hr
  have hd : 0 < (s.dimension hx l d : ℝ) := Nat.cast_pos.mpr (s.dimension_pos hx l d)
  exact ⟨Nat.cast_pos (α := ℝ) |>.mp (by linarith), by linarith⟩

def rawShort := 4 ^ s.f * RankSource.shortBound (modulus (a := a) (x := x))
  s.f (k x) (Scales.A x * Scales.a a.Q x)

theorem source_of_raw (hx : 8 ≤ x) (h : D x * Scales.A x = T x) {v : ℝ}
    (hv : v ≤ s.rawShort) : √v ≤ exp (s.sourceCost / 2) := by
  have hD : 0 < modulus (a := a) (x := x) :=
    Nat.mul_pos (Int.natAbs_pos.mpr (discr_ne_zero a.F)) (q_pos a.Q_pos x)
  have hf : 0 < s.f := (T_pos _).trans_le (s.marks h).2.1
  have hk : 0 < k x := (show 0 < x by omega).trans_le (k_bounds (by omega)).1
  apply Real.sqrt_le_iff.mpr
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, sourceCost,
    Arch.short_exp hD hf hk]
  exact ⟨(exp_pos _).le, hv⟩

end Colmez.ChosenBottom.Stage
