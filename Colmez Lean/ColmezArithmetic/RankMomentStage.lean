import ColmezArithmetic.RankMomentMass
import ColmezArithmetic.RankMomentRoom

/-!
# Mass and terminal intervals on the actual stage

The rank and degree margins put the entire interval from k to R
in the range of the one-vector estimate. The root discriminant
is controlled by the same b as the two auxiliary primes.
-/
noncomputable section
open New NumberField SharedLean.CM Real Finset
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x)

include h

theorem moment_terminal : log (l.N : ℝ) ∈ Set.Icc
    ((m x : ℝ) * log (o a.Q x) + ((m x : ℝ) - 1) *
      (log ((l.p₀ * l.p₁ : ℕ) : ℝ) + log (rootDiscr s.L) - log (2*π)) -
      15/2 * Scales.L a.Q x)
    ((m x : ℝ) * log (o a.Q x) + ((m x : ℝ) - 1) *
      (log ((l.p₀ * l.p₁ : ℕ) : ℝ) + log (rootDiscr s.L) - log (2*π)) -
      15/2 * Scales.L a.Q x + Scales.L a.Q x / 16) := by
  have hr := New.rootDiscr_pos s.L
  have hp := Nat.mul_pos l.first.prime.pos l.second.prime.pos
  have ht := l.terminal_log
  rw [levelEndpoint, log_div (by positivity) (by positivity),
    log_mul (by positivity) hr.ne'] at ht
  exact ⟨ht.1,ht.2.trans (add_le_add_right h.toFillingSize.width _)⟩

include hx hc in
theorem moment_mass [WeilData s.L] :
    |log (mass s.L (R x)) - log (mass s.L (k x)) -
      s.f * (((m x : ℝ) - 1) * k x *
        (log (rootDiscr s.L) - log (2*π)) + ∑ i ∈ Ico (k x) (R x), log (i.factorial : ℝ))| ≤
        4 * s.f * (m x : ℝ)^2 * Scales.L a.Q x := by
  have hr : |log (rootDiscr s.L)| ≤ Scales.L a.Q x := by
    rw [abs_of_nonneg (log_nonneg (one_le_rootDiscr s.L))]
    exact log_le_log (New.rootDiscr_pos s.L) (s.filling_root_le h)
  have hk : 4 * (s.initialShape hx).ϱ + 12 ≤ (s.initialShape hx).k := by
    have := s.filling_k_linear hx h
    omega
  have hf : 8 * s.f ≤ 2 ^ (s.initialShape hx).ϱ := by
    have hb := h.toFillingSize.f_thousand (s.filling_degree h hc)
    have hp : b a.Q x ^ 10 ≤ 2 ^ (s.initialShape hx).ϱ := by
      exact_mod_cast h.toFillingSize.ten_power a.Q_pos (s.filling_length hx)
    exact (show 8 * s.f ≤ b a.Q x by omega).trans ((Nat.le_self_pow (by decide) _).trans hp)
  have he : (s.initialShape hx).k - 1 + m x = (s.initialShape hx).r := by
    rw [s.shape_k hx, s.shape_r hx, lower_rank hx]
  have ht := mass_log (s.initialShape hx) _ (L_one a.Q_pos x) hr h.toFillingSize.log_pi hk hf
    (s.filling_length hx) he
  rw [s.shape_k hx, s.shape_r hx] at ht
  exact ht

end Colmez.ChosenBottom.Stage
