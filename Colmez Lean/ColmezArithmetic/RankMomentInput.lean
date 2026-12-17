import ColmezArithmetic.RankMomentRoom
import ColmezArithmetic.RankFillingCoordinates

/-!
# The uncancelled factorial and symmetric-power dimension

The mark set enters only through its cardinality, bounded by f.
Combine the two factors before taking logarithms so that their
total charge is at most 5/4 of f k L.
-/
noncomputable section
open New NumberField Real SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (h : a.FillingRoom x)

theorem input_count_pos : 0 < Fintype.card (s.Input hx 0) := by
  rw [s.input_count hx]
  have hk := (k_bounds (by omega : 4 ≤ x)).1
  exact pow_pos (Nat.choose_pos (by omega)) _

include h

theorem input_factorial : Fintype.card (s.Input hx 0) * (k x - 1).factorial ^ s.f ≤
    (x ^ 8 * b a.Q x) ^ (k x * s.f) := by
  have hk := (k_bounds (by omega : 4 ≤ x)).1
  have hk' := (k_bounds (by omega : 4 ≤ x)).2
  have h₁ : k x ≤ b a.Q x := hk'.trans (h.toArchSize.bessel_small (by decide))
  have hb := b_pos a.Q_pos x
  have h₂ : k x + Scales.a a.Q x ≤ x ^ 2 * b a.Q x := by
    rw [Scales.a]
    have ht : x+1 ≤ x^2 := by nlinarith
    calc
      _ ≤ b a.Q x + x * b a.Q x := Nat.add_le_add_right h₁ _
      _ = (x+1) * b a.Q x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  have h₃ : Fintype.card (s.Input hx 0) ≤ ((x^2 * b a.Q x) ^ k x) ^ s.f := by
    rw [s.input_count hx]
    have h₄ : (k x + Scales.a a.Q x - 1).choose (Scales.a a.Q x) ≤ (x^2 * b a.Q x)^k x := by
      grw [Nat.sub_le, ← Nat.choose_symm_add, Nat.choose_le_pow, h₂]
    exact (Nat.pow_le_pow_left h₄ _).trans (Nat.pow_le_pow_right (by positivity)
      (Finset.card_le_univ _))
  have h₄ : (k x - 1).factorial ≤ (x^6)^k x :=
    ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans hk') _)).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _))
  refine (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left h₄ _)).trans_eq ?_
  rw [← mul_pow, ← mul_pow, ← pow_mul]
  congr 1
  ring

theorem input_factorial_log :
    log (Fintype.card (s.Input hx 0)) + s.f * log ((k x-1).factorial : ℝ) ∈
      Set.Icc 0 (s.f * (k x : ℝ) * (5/4 * Scales.L a.Q x)) := by
  have hp := s.input_count_pos hx
  have hp' := (k x-1).factorial_pos
  have hb := b_pos a.Q_pos x
  have h₁ := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hp (pow_pos hp' s.f)))
    (Nat.cast_le.mpr (s.input_factorial hx h))
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,log_pow,log_mul (by positivity) (by positivity),
    log_pow,Nat.cast_ofNat,Nat.cast_mul] at h₁
  refine ⟨add_nonneg (log_natCast_nonneg _) (mul_nonneg (by positivity) (log_natCast_nonneg _)),h₁.trans ?_⟩
  rw [mul_comm (k x : ℝ)]
  exact mul_le_mul_of_nonneg_left (show 8 * log x + Scales.L a.Q x ≤ 5/4 * Scales.L a.Q x by
    linarith [h.toFillingSize.log_x_small,h.toFillingSize.log_large]) (by positivity)

end Colmez.ChosenBottom.Stage
