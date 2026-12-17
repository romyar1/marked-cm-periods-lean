import ColmezArithmetic.RankFillingData

/-!
# The marked skew element at infinity

There are only finitely many values of the chosen imaginary element
under the bottom embeddings. Their norms and reciprocal norms are
therefore bounded by b at every sufficiently large stage.
-/
noncomputable section
open NumberField New SharedLean.CM Real Filter
open scoped Classical
namespace Colmez.RankFilling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem realM_bounds (v : InfinitePlace E)
    (hd : ‖Φ v S.deltaE.val‖ ≤ S.b) (hi : ‖Φ v S.deltaE.val‖⁻¹ ≤ S.b) :
    1 ≤ |S.realM v| ∧ |S.realM v| ≤ S.b ^ 23 := by
  have hb := S.thousand_le_b
  have hb₀ := S.one_le_b
  have hpos : 0 < ‖Φ v S.deltaE.val‖ :=
    norm_pos_iff.mpr (map_ne_zero_iff _ (Φ v).injective |>.mpr S.deltaE.ne_zero)
  have h₁ : 2 * π * S.b ≤ S.M := by
    calc
      _ ≤ S.b * S.b := mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (by linarith)
      _ = S.b ^ 2 := (sq _).symm
      _ ≤ S.b ^ 19 := pow_le_pow_right₀ hb₀ (by decide)
      _ ≤ _ := S.le_M
  have h₂ : (S.M : ℝ) ≤ S.b ^ 22 := by
    rw [Filling.M, Nat.cast_mul, show 22 = 11 + 11 by decide, pow_add]
    exact mul_le_mul (S.levelPrime_le 0) (S.levelPrime_le 1) (by positivity) (by positivity)
  rw [S.abs_realM_eq]
  constructor
  · rw [le_div_iff₀ (by positivity), one_mul]
    calc
      _ ≤ 2 * π * (S.b * ‖Φ v S.deltaE.val‖) :=
        le_mul_of_one_le_right (by positivity) ((inv_le_iff_one_le_mul₀ hpos).mp hi)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ hpos.le
  · calc
      _ ≤ (S.M : ℝ) * ‖Φ v S.deltaE.val‖ :=
        div_le_self (by positivity) (by linarith [pi_gt_three])
      _ ≤ S.b ^ 22 * S.b := mul_le_mul h₂ hd hpos.le (by positivity)
      _ = S.b ^ 23 := (pow_succ _ _).symm

end Colmez.RankFilling

namespace Colmez.ChosenBottom
open Scales RankFilling
variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
  {η : E →ₐ[ℚ] ℂ} (a : ChosenBottom S η)

def SkewRoom (x : ℕ) : Prop :=
  ∀ ρ : a.F →+* ℂ, ‖ρ (a.imaginary : a.F)‖ ≤ b a.Q x ∧ ‖ρ (a.imaginary : a.F)‖⁻¹ ≤ b a.Q x

theorem skewRoom : ∀ᶠ x in atTop, a.SkewRoom x := by
  unfold SkewRoom
  refine eventually_all.mpr fun ρ ↦ ?_
  filter_upwards [archSize a.Q_pos, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ‖ρ (a.imaginary : a.F)‖), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ‖ρ (a.imaginary : a.F)‖⁻¹)] with x h h₁ h₂
  exact ⟨h₁.trans (Nat.cast_le.mpr h.bessel_large),h₂.trans (Nat.cast_le.mpr h.bessel_large)⟩

namespace Stage
variable {K : Type} [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [W : WeilData s.L]
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)
    (hr : a.SkewRoom x) (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))

local notation "D₀" => s.fillingData hx l hc h B

include hr hj in
theorem fillingData_real (v : InfinitePlace s.L) :
    ‖Φ v (D₀).deltaE.val‖ ≤ (D₀).b ∧ 1 ≤ |(D₀).realM v| ∧ |(D₀).realM v| ≤ (D₀).b ^ 23 := by
  have he : (D₀).deltaE.val = algebraMap a.F s.L (a.imaginary : a.F) := by
    change -W.j⁻¹ = _
    rw [hj, neg_div, one_div, inv_neg, inv_inv, neg_neg]
  have hv : ‖Φ v (D₀).deltaE.val‖ ≤ (D₀).b ∧ ‖Φ v (D₀).deltaE.val‖⁻¹ ≤ (D₀).b := by
    rw [he]
    exact hr ((Φ v).comp (algebraMap a.F s.L))
  exact ⟨hv.1,realM_bounds D₀ v hv.1 hv.2⟩

end Stage
end Colmez.ChosenBottom
