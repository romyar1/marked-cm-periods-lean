import ColmezArithmetic.StageHeight
import Colmez.StageCosts

/-!
# Determinant parameters from the actual marked cyclotomic field

All degree, cutoff, discriminant, level and finite error terms in the
window below are functions of the chosen stage and three split primes.
-/
noncomputable section
open New NumberField SharedLean.CM Filter Real Finset
open scoped Classical
namespace Colmez.ChosenBottom
open Scales
variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} {a : ChosenBottom S η} {x : ℕ}

/-- The exponent and implied constants are chosen once for the tower. -/
structure Budget (a : ChosenBottom S η) where
  n : ℕ
  large : 61 ≤ n
  c : ℕ → ℝ
  fixed : ∀ p ∈ a.Q.primeFactors, 0 ≤ c p
  C : ℝ
  minimum : 80 ≤ C
  loss : 6 + fixedConstant a.Q.primeFactors c ≤ C
  degree : Fintype.card (InfinitePlace a.F) * (a.Q : ℝ) ≤ C

namespace Stage
variable (s : Stage a x)

abbrev Levels := SplitLevels a.F s.L (discr a.F).natAbs a.Q x

def long : Finset (InfinitePlace s.L) :=
  {u : InfinitePlace s.L | (Φ u).comp (algebraMap a.F s.L) = (Φ s.w).comp (algebraMap a.F s.L) ∧
    Φ u (s.ζ ^ A x) = Φ s.w (s.ζ ^ A x)}.toFinset

def f := Fintype.card (InfinitePlace s.L)

theorem long_card (h : D x * A x = T x) : s.long.card = A x := by
  rw [long, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  exact (s.marks h).1

theorem degree (B : Budget a) (h : D x * A x = T x) : (s.f : ℝ) ≤ B.C * T x := by
  have he : (s.f : ℝ) ≤ (Fintype.card (InfinitePlace a.F) : ℝ) * a.Q * D x * A x := by
    exact_mod_cast (s.marks h).2.2
  rw [mul_assoc, ← Nat.cast_mul (α := ℝ) (D x) (A x), h] at he
  exact he.trans (mul_le_mul_of_nonneg_right B.degree (by positivity))

def terminal (l : s.Levels) : Nat.Primes := ⟨l.N, l.terminal.prime⟩

theorem level_cutoff (l : s.Levels) (p : Nat.Primes)
    (hp : p.val ∣ l.p₀ * l.p₁ ∨ p = s.terminal l) : Y x < p.val := by
  have hL := L_lower a.Q_pos x
  have hW : W x ≤ Scales.L a.Q x := (le_self_pow₀ (W_one x) (by decide : 6 ≠ 0)).trans hL
  have hlog : log (Y x) < log l.p₀ := by
    linarith [log_Y_bound x, W_one x, l.first_log.1]
  have hy : Y x < l.p₀ := Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr (Y_pos _))
    (Nat.cast_pos.mpr l.first.prime.pos)).mp hlog)
  rcases hp with h | rfl
  · rcases p.property.dvd_mul.mp h with h | h
    · rwa [(Nat.prime_dvd_prime_iff_eq p.property l.first.prime).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq p.property l.second.prime).mp h]
      exact hy.trans l.first_lt_second
  · exact (hy.trans l.first_lt_second).trans l.second_lt_terminal

def window (l : s.Levels) (B : Budget a) (β : ℕ → ℕ → ℝ) : ImageWindow where
  a := Scales.a a.Q x
  Y := Y x
  m := m x
  A := A x
  o := o a.Q x
  M := (l.p₀ * l.p₁ : ℕ)
  N := l.N
  rd := rootDiscr s.L
  L := Scales.L a.Q x
  arch := 0
  archError := 0
  finite := 2 * ∑ p ∈ Nat.primesLE (Y x),
    ((m x : ℝ) * A x * Scales.a a.Q x * exitWeight β p (Y x) -
      entryLoss a.Q B.n x s.f B.c p) * log p
  finiteError := primeLoss a.Q B.n x s.f B.c
  charge := (m x : ℝ) * s.f * b a.Q x * log l.N

end Stage

structure Regular (B : Budget a) (x : ℕ) : Prop where
  pos : 1 ≤ x
  count : D x * A x = T x
  root : ∀ s : Stage a x, |log (rootDiscr s.L)| ≤ B.C * log x
  loss : ∀ s : Stage a x, |primeLoss a.Q B.n x s.f B.c| ≤
    B.C * ((m x : ℝ) * A x * Scales.a a.Q x * ((1 + log (Y x)) ^ 2 / D x) +
      (m x : ℝ) * s.f * x ^ B.n * ((o a.Q x : ℝ) + Y x))

theorem Budget.regular (B : Budget a) : ∀ᶠ x in atTop, Regular B x := by
  filter_upwards [eventually_ge_atTop 1, marks_count, stage_log_root a.F a.Q_pos,
    primeLoss_bound a.Q_pos B.large B.fixed B.loss] with x hx hc hr hl
  refine ⟨hx, hc, fun s => ?_, fun s => ?_⟩
  · exact (hr s.L).trans (mul_le_mul_of_nonneg_right (by linarith [B.minimum])
      (log_nonneg (by exact_mod_cast hx)))
  · have he : A x ≤ s.f := by rw [← s.long_card hc]; exact card_le_univ _
    exact hl s.f he (T_pos x |>.trans_le (s.marks hc).2.1) (s.degree B hc)

end Colmez.ChosenBottom
