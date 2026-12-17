import ColmezArithmetic.SeparationDiscr
import ColmezArithmetic.SeparationField

/-!
# Selection of the levels and Gaussian generators

For a given stage, the only analytic input in this module is a uniform
split-prime window for the fixed normal closure. The endpoint depends
on the first two choices. The argument allows that dependence.
-/

noncomputable section
namespace Colmez.Scales
open Filter Real NumberField New
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {C Q x : ℕ}

/-- The properties common to the two auxiliary primes and the terminal
prime, including complete splitting in both fields. -/
structure LevelPrime (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    (C Q x p : ℕ) : Prop where
  prime : p.Prime
  congruent : p ≡ 1 [MOD levelModulus C Q x]
  baseSplit : SplitsCompletely (galoisClosureC F) p
  stageSplit : SplitsCompletely E p

/-- All the choices in the levels lemma, with strict order of the three
primes and with the product estimate used in the subsequent bounds. -/
structure SplitLevels (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    (C Q x : ℕ) where
  p₀ : ℕ
  p₁ : ℕ
  N : ℕ
  first : LevelPrime F E C Q x p₀
  second : LevelPrime F E C Q x p₁
  terminal : LevelPrime F E C Q x N
  first_lt_second : p₀ < p₁
  second_lt_terminal : p₁ < N
  first_log : log p₀ ∈ Set.Icc (10 * L Q x) (11 * L Q x)
  second_log : log p₁ ∈ Set.Icc (10 * L Q x) (11 * L Q x)
  product_log : log ((p₀ * p₁ : ℕ) : ℝ) ∈ Set.Icc (20 * L Q x) (22 * L Q x)
  terminal_log : log N ∈ Set.Icc (levelEndpoint Q x (p₀ * p₁) (rootDiscr E))
    (levelEndpoint Q x (p₀ * p₁) (rootDiscr E) + √(L Q x))

/-- Uniformity in the modulus is needed only for the fixed normal
closure, independently of the cyclotomic stage. -/
def SplitWindow (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] {U W : ℝ}, 1 ≤ U →
    c * (log (n * U) + 1) ^ 2 ≤ W → W ≤ U →
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD n] ∧ SplitsCompletely K p ∧ log p ∈ Set.Icc U (U + W)

private theorem nat_lt_of_log_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : log a < log b) : a < b := by
  exact Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)).mp h)

/-- Simultaneous level selection, uniformly in all realizations of the
cyclotomic extension of the prescribed order. -/
theorem levels_of_splitWindow (hw : SplitWindow (galoisClosureC F))
    (hC : 0 < C) (hQ : 0 < Q) (h₂ : 2 ∣ Q) (h₃ : 3 ∣ Q) :
    ∀ᶠ x : ℕ in atTop, ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
      [IsCyclotomicExtension {q Q x} F E], Nonempty (SplitLevels F E C Q x) := by
  obtain ⟨c, hc, hsplit⟩ := hw
  filter_upwards [level_width hQ C hc hC, stage_log_root F hQ, level_root_small hQ 23,
    levelEndpoint_bounds hQ, tendsto_L hQ |>.eventually (eventually_ge_atTop 9),
    five_L_le_x hQ, eventually_ge_atTop 11] with x hwidth hroot hroot' hB hL hlx hx E _ _ _ _
  have hq : NeZero (q Q x) := ⟨(q_pos hQ x).ne'⟩
  have hu : NeZero (levelModulus C Q x) := ⟨(levelModulus_pos hC hQ x).ne'⟩
  have hLp : 0 < L Q x := by linarith
  have hchoose (U : ℝ) (hU : U ∈ Set.Icc (L Q x) ((x : ℝ) ^ 3)) :
      ∃ p : ℕ, LevelPrime F E C Q x p ∧ log p ∈ Set.Icc U (U + √(L Q x)) := by
    obtain ⟨hU1, hwidth', hU2⟩ := hwidth U hU
    obtain ⟨p, hp, he, hs, hl⟩ := hsplit hU1 hwidth' hU2
    have hF := hs.of_algHom hp (toGaloisClosureC F (Classical.choice inferInstance))
    have hE : SplitsCompletely E p :=
      hF.of_isCyclotomicExtension hp (he.of_dvd (q_dvd_levelModulus h₂ h₃ C x))
    exact ⟨p, ⟨hp, he, hs, hE⟩, hl⟩
  have hsmall : 3 * √(L Q x) ≤ L Q x := by
    nlinarith [sqrt_nonneg (L Q x), sq_sqrt hLp.le]
  have hbig : 11 * L Q x ≤ (x : ℝ) ^ 3 := by
    have hx' : (11 : ℝ) ≤ x := by exact_mod_cast hx
    calc
      _ ≤ (x : ℝ) * x := by gcongr; linarith
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by decide)
  have hs := sqrt_pos.mpr hLp
  obtain ⟨p₀, hp₀, h₀, h₀'⟩ := hchoose (10 * L Q x) ⟨by linarith, by linarith⟩
  obtain ⟨p₁, hp₁, h₁, h₁'⟩ := hchoose (10 * L Q x + 2 * √(L Q x))
    ⟨by linarith, by linarith⟩
  have hM : log ((p₀ * p₁ : ℕ) : ℝ) ∈ Set.Icc (20 * L Q x) (22 * L Q x) := by
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr hp₀.prime.ne_zero)
      (Nat.cast_ne_zero.mpr hp₁.prime.ne_zero)]
    constructor <;> linarith
  obtain ⟨hBlo, hBhi⟩ := hB (p₀ * p₁) (rootDiscr E) (Nat.mul_pos hp₀.prime.pos hp₁.prime.pos)
    (rootDiscr_pos E) hM ((hroot E).trans hroot')
  obtain ⟨N, hN, hNlog⟩ := hchoose (levelEndpoint Q x (p₀ * p₁) (rootDiscr E))
    ⟨by linarith, hBhi⟩
  exact ⟨⟨p₀, p₁, N, hp₀, hp₁, hN, nat_lt_of_log_lt hp₀.prime.pos hp₁.prime.pos (by linarith),
    nat_lt_of_log_lt hp₁.prime.pos hN.prime.pos (by linarith [hNlog.1]),
    ⟨h₀, by linarith⟩, ⟨by linarith, by linarith⟩, hM, hNlog⟩⟩

theorem LevelPrime.sum_squares {p : ℕ} (h : LevelPrime F E C Q x p)
    (h4 : 4 ∣ Q) (h₃ : 3 ∣ Q) : ∃ a b : ℕ, p = a ^ 2 + b ^ 2 := by
  have h₂ : 2 ∣ Q := dvd_trans (by decide : 2 ∣ 4) h4
  have hd : 4 ∣ levelModulus C Q x :=
    (h4.trans (dvd_mul_right _ _)).trans (q_dvd_levelModulus h₂ h₃ C x)
  have hp : p % 4 = 1 := h.congruent.of_dvd hd
  have : Fact p.Prime := ⟨h.prime⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact ⟨a, b, hab.symm⟩

/-- Gaussian representatives in the actual ring of integers of F. -/
theorem gaussian_norm [IsCMField F] {i : F} (hi : i ^ 2 = -1) {n a b : ℕ}
    (h : n = a ^ 2 + b ^ 2) :
    ∃ z : 𝓞 F, (z : F) = a + b * i ∧ z * star z = (n : 𝓞 F) := by
  have hi' : i ^ 2 = -((1 : ℕ) : F) := by simpa using hi
  have hint : IsIntegral ℤ i := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hi]; exact isIntegral_one.neg)
  let z : 𝓞 F := ⟨a + b * i, (isIntegral_natCast a).add ((isIntegral_natCast b).mul hint)⟩
  refine ⟨z, rfl, RingOfIntegers.ext ?_⟩
  change ((a : F) + b * i) * (SharedLean.CM.conjugation F).val (a + b * i) = (n : F)
  rw [map_add, map_mul, map_natCast, map_natCast,
    conjugation_imaginary_sqrt (by decide : 0 < 1) hi', h]
  push_cast
  linear_combination -(b : F) ^ 2 * hi

theorem SplitLevels.gaussian_generators [IsCMField F] (l : SplitLevels F E C Q x)
    (h4 : 4 ∣ Q) (h₃ : 3 ∣ Q) {i : F} (hi : i ^ 2 = -1) :
    ∃ z w : 𝓞 F, z * star z = ((l.p₀ * l.p₁ : ℕ) : 𝓞 F) ∧ w * star w = (l.N : 𝓞 F) := by
  obtain ⟨a, b, hab⟩ := l.first.sum_squares h4 h₃
  obtain ⟨c, d, hcd⟩ := l.second.sum_squares h4 h₃
  obtain ⟨e, f, hef⟩ := Nat.sq_add_sq_mul hab hcd
  obtain ⟨g, k, hgk⟩ := l.terminal.sum_squares h4 h₃
  obtain ⟨z, -, hz⟩ := gaussian_norm hi hef
  obtain ⟨w, -, hw⟩ := gaussian_norm hi hgk
  exact ⟨z, w, hz, hw⟩

end Colmez.Scales
