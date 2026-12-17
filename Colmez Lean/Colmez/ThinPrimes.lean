import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The thin cyclotomic coordinate and the discarded primes

Sections 3 and 8 of *Marked periods of CM abelian varieties and the Colmez conjecture*.
The coordinate is a unit modulo a power of two. We use the order of the unit
`-p` in place of the paper's factorization of `p^h + 1`. The progression
estimate sums over all possible integer indices, independently of primality.
-/

namespace Colmez

open Finset

/-- A power congruent to `-1` modulo a multiple of four has odd exponent. -/
theorem odd_of_four_dvd_pow_add_one {p h : ℕ} (hd : 4 ∣ p ^ h + 1) : Odd h := by
  rw [← Nat.not_even_iff_odd]
  rintro ⟨k, rfl⟩
  have hs : ∀ x : ZMod 4, x * x + 1 ≠ 0 := by decide
  apply hs ((p : ZMod 4) ^ k)
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, pow_add] using
    (ZMod.natCast_eq_zero_iff _ _).mpr hd

/-- Reduction of every positive-power collision to a single progression. -/
theorem two_pow_dvd_pow_add_one_iff {p h k : ℕ} (hk : 2 ≤ k) :
    2 ^ k ∣ p ^ h + 1 ↔ Odd h ∧ 2 ^ k ∣ p + 1 := by
  have hmod (n : ℕ) : 2 ^ k ∣ n + 1 ↔ (n : ZMod (2 ^ k)) = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, eq_neg_iff_add_eq_zero]
  constructor
  · intro hd
    have hh := odd_of_four_dvd_pow_add_one
      ((show 4 ∣ 2 ^ k from pow_dvd_pow 2 hk).trans hd)
    refine ⟨hh, (hmod p).mpr ?_⟩
    have he : (-(p : ZMod (2 ^ k))) ^ h = 1 := by
      have he' := (hmod _).mp hd
      rw [Nat.cast_pow] at he'
      rw [hh.neg_pow, he', neg_neg]
    obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one he (by rintro rfl; simp at hh)
    rw [← hu] at he
    have hu' : u ^ h = 1 := Units.ext he
    have hc : h.Coprime (Nat.totient (2 ^ k)) := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simpa using hh.coprime_two_right.pow_right (k - 1)
    have hu1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
      (orderOf_dvd_of_pow_eq_one hu') (orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)))
    rw [hu1, Units.val_one] at hu
    exact neg_eq_iff_eq_neg.mp hu.symm
  · rintro ⟨hh, hp⟩
    rw [hmod, Nat.cast_pow, (hmod _).mp hp, hh.neg_pow, one_pow]

/-- A common invertible label at the two ends of a conjugated Frobenius
exit forces the prime into the discarded progression. -/
theorem progression_of_long_exit {p h k : ℕ} (hk : 2 ≤ k)
    {t : ZMod (2 ^ k)} (ht : IsUnit t)
    (hexit : -(p : ZMod (2 ^ k)) ^ h * t = t) :
    Odd h ∧ 2 ^ k ∣ p + 1 := by
  apply (two_pow_dvd_pow_add_one_iff hk).mp
  have he : -(p : ZMod (2 ^ k)) ^ h = 1 :=
    ht.mul_left_inj.mp (hexit.trans (one_mul t).symm)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    neg_eq_iff_eq_neg.mp he, neg_add_cancel]

/-- A uniform progression bound valid for any subset, including the primes.
Only the elementary harmonic-sum bound is used. -/
theorem progression_log_sum_le {D Y : ℕ} (hD : 4 ≤ D) (hY : 1 ≤ Y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p < Y ∧ D ∣ p + 1) :
    ∑ p ∈ P, Real.log p / (p - 1 : ℝ) ≤ 2 * (1 + Real.log Y) ^ 2 / D := by
  let j (p : ℕ) := (p + 1) / D
  have hDj (p : ℕ) (hp : p ∈ P) : D * j p = p + 1 :=
    Nat.mul_div_cancel' (hP p hp).2
  have hinj : Set.InjOn j ↑P := by
    intro p hp q hq he
    apply Nat.add_right_cancel (m := 1)
    rw [← hDj p hp, ← hDj q hq, he]
  have hsub : P.image j ⊆ Icc 1 Y := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    refine mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans (hP p hp).1⟩
    by_contra! h
    have hj : j p = 0 := by omega
    have hx := hDj p hp
    simp [hj] at hx
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY)
  have hh : ∑ i ∈ Icc 1 Y, (i : ℝ)⁻¹ ≤ 1 + Real.log Y := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log Y
  calc
    _ ≤ ∑ p ∈ P, 2 * Real.log Y / D * (j p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have hj := (mem_Icc.mp (hsub (mem_image_of_mem j hp))).1
      have hj' : (0 : ℝ) < j p := by exact_mod_cast hj
      have hp3 : 3 ≤ p := by
        have h := Nat.le_of_dvd (Nat.succ_pos p) (hP p hp).2
        omega
      have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hx : (D : ℝ) * j p = (p : ℝ) + 1 := by exact_mod_cast hDj p hp
      have hlogp := Real.log_le_log (show (0 : ℝ) < p by linarith)
        (show (p : ℝ) ≤ Y by exact_mod_cast (hP p hp).1.le)
      rw [← div_eq_mul_inv, ← div_mul_eq_div_div]
      have hpos : (0 : ℝ) < p - 1 := by linarith
      rw [div_le_div_iff₀ hpos (by positivity), hx]
      nlinarith [mul_le_mul_of_nonneg_right hlogp (show (0 : ℝ) ≤ p + 1 by positivity)]
    _ = 2 * Real.log Y / D * ∑ i ∈ P.image j, (i : ℝ)⁻¹ := by
      rw [sum_image hinj, mul_sum]
    _ ≤ 2 * Real.log Y / D * (1 + Real.log Y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hh
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hD'.le
      nlinarith

/-- Finite presentation of the exit sum `G_p`. Exponents with `p^h ≥ Y`
contribute zero, so only finitely many exponents are needed. -/
noncomputable def exitGain (p Y : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ h ∈ S, max ((p : ℝ)⁻¹ ^ h - (Y : ℝ)⁻¹) 0

/-- Removing even all the positive exponents of one prime costs at most
the whole geometric sum, with the constant term removed. -/
theorem exitGain_le {p Y : ℕ} (hp : 1 < p) {S : Finset ℕ} (hS : 0 ∉ S) :
    exitGain p Y S ≤ 1 / (p - 1 : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hi := inv_lt_one_of_one_lt₀ hp'
  have hn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hge := (summable_geometric_of_lt_one hn hi).sum_le_tsum (insert 0 S)
    (fun _ _ => by positivity)
  rw [sum_insert hS, pow_zero, tsum_geometric_of_lt_one hn hi] at hge
  have hcalc : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + 1 / (p - 1 : ℝ) := by
    have hd : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hi' : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
    field_simp
    ring
  rw [hcalc] at hge
  refine le_trans ?_ (le_of_add_le_add_left hge)
  apply sum_le_sum
  intro h _
  exact max_le (sub_le_self _ (by positivity)) (by positivity)

/-- The number of selected positive exponents is bounded by the
integer logarithm used in Chebyshev's prime-power identity. -/
theorem card_exits_le_log {p Y : ℕ} (hp : 1 < p) {S : Finset ℕ}
    (hS : ∀ h ∈ S, 0 < h ∧ p ^ h < Y) : S.card ≤ Nat.log p Y := by
  have hs : S ⊆ Ioc 0 (Nat.log p Y) := by
    intro h hh
    exact mem_Ioc.mpr ⟨(hS h hh).1, Nat.le_log_of_pow_le hp (hS h hh).2.le⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hs

/-- Legendre's formula gives a bound on the factorial discrepancy for
one derivative multiplicity, including the case `t = 0`. -/
theorem factorial_discrepancy_le {p t H : ℕ} (hp : p.Prime) (ht : t ≤ H) :
    (t : ℝ) / (p - 1 : ℝ) - multiplicity p t.factorial ≤ 1 + Real.logb p H := by
  have hlog := Real.natLog_le_logb H p
  have hdigit : (p.digits t).sum ≤ (Nat.log p H + 1) * (p - 1) := by
    by_cases ht0 : t = 0
    · simp [ht0]
    have hlist (l : List ℕ) (hl : ∀ d ∈ l, d < p) : l.sum ≤ l.length * (p - 1) := by
      induction l with
      | nil => simp
      | cons d l ih =>
        rw [List.sum_cons, List.length_cons, Nat.succ_mul, add_comm]
        exact Nat.add_le_add (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)))
          (Nat.le_sub_one_of_lt (hl d List.mem_cons_self))
    have hs := hlist (p.digits t) (fun _ hd => Nat.digits_lt_base hp.one_lt hd)
    rw [Nat.length_digits _ _ hp.one_lt ht0] at hs
    exact hs.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.log_mono_right ht) _))
  have hid := hp.sub_one_mul_multiplicity_factorial (n := t)
  have hleg : ((p : ℝ) - 1) * multiplicity p t.factorial =
      (t : ℝ) - (p.digits t).sum := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_lt.le, ← Nat.cast_mul, hid,
      Nat.cast_sub (Nat.digit_sum_le _ _)]
  have hds : ((p.digits t).sum : ℝ) ≤ ((Nat.log p H : ℝ) + 1) * (p - 1 : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast hdigit
  have hpos : (0 : ℝ) < p - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [sub_le_iff_le_add, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right hlog hpos.le]

/-- Chebyshev's inequality summed over an arbitrary subset of the primes. -/
theorem prime_power_log_sum_le {Y : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p < Y ∧ p.Prime) :
    ∑ p ∈ P, (Nat.log p Y : ℝ) * Real.log p ≤ (Real.log 4 + 4) * Y := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self (x := Y) (by positivity))
  rw [Chebyshev.psi_eq_sum_mul_log_prime]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp =>
    Nat.mem_primesLE.mpr ⟨(hP p hp).1.le, (hP p hp).2⟩) ?_
  intro p hp _
  exact mul_nonneg (by positivity) (Real.log_nonneg
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))

/-- Summation of the factorial allowance. The logarithmic weight
cancels exactly against the change of base in `logb p H`. -/
theorem factorial_log_sum_le {Y H : ℕ} (hH : 1 ≤ H) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p < Y ∧ p.Prime) :
    ∑ p ∈ P, (1 + Real.logb p H) * Real.log p ≤ (Real.log 4 + Real.log H) * Y := by
  have hsize : P.card ≤ Y :=
    (card_le_card (show P ⊆ range Y from fun p hp => mem_range.mpr (hP p hp).1)).trans_eq
      (card_range _)
  have htheta : ∑ p ∈ P, Real.log p ≤ Real.log 4 * Y := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := Y) (by positivity))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp =>
      Nat.mem_primesLE.mpr ⟨(hP p hp).1.le, (hP p hp).2⟩) ?_
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
  calc
    _ = ∑ p ∈ P, (Real.log p + Real.log H) := by
      apply sum_congr rfl
      intro p hp
      have hlog := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast (hP p hp).2.one_lt)
      rw [Real.logb, add_mul, one_mul, div_mul_cancel₀ _ hlog.ne']
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_mul, mul_comm (Real.log H)]
      exact add_le_add htheta (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize)
        (Real.log_nonneg (by exact_mod_cast hH)))

/-- An embedding-independent error allowance for a single edge in
Proposition 8.1. The bound on the number of factorials is `B = f n^3`.
The last two losses are charged even at discarded primes. -/
noncomputable def goodPrimeError (D Y H : ℕ) (A a J B : ℝ) (p : ℕ) : ℝ :=
  if p < Y then
    (if D ∣ p + 1 then A * a / (p - 1 : ℝ) else 0) +
      A * J * Nat.log p Y + B * (1 + Real.logb p H)
  else 0

theorem goodPrimeError_of_ge {D Y H p : ℕ} {A a J B : ℝ} (hp : Y ≤ p) :
    goodPrimeError D Y H A a J B p = 0 := by
  simp [goodPrimeError, not_lt.mpr hp]

theorem goodPrimeError_nonneg {D Y H p : ℕ} {A a J B : ℝ} (hp : p.Prime)
    (hH : 1 ≤ H) (hA : 0 ≤ A) (ha : 0 ≤ a) (hJ : 0 ≤ J) (hB : 0 ≤ B) :
    0 ≤ goodPrimeError D Y H A a J B p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlog := Real.logb_nonneg hp' (show (1 : ℝ) ≤ H by exact_mod_cast hH)
  have hd := sub_pos.mpr hp'
  unfold goodPrimeError
  split_ifs <;> positivity

/-- Explicit weighted sum of all three errors. `P` may be any finite set
of good primes, and need not stop at the cutoff. No equidistribution
estimate for primes in the progression is required. -/
theorem goodPrimeError_log_sum_le {D Y H : ℕ} {A a J B : ℝ}
    (hD : 4 ≤ D) (hY : 1 ≤ Y) (hH : 1 ≤ H)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, goodPrimeError D Y H A a J B p * Real.log p ≤
      A * a * (2 * (1 + Real.log Y) ^ 2 / D) +
      A * J * ((Real.log 4 + 4) * Y) + B * ((Real.log 4 + Real.log H) * Y) := by
  let S := P.filter (· < Y)
  let T := S.filter (fun p => D ∣ p + 1)
  have hS (p : ℕ) (hp : p ∈ S) : p < Y ∧ p.Prime :=
    ⟨(mem_filter.mp hp).2, hP p (mem_filter.mp hp).1⟩
  have hT (p : ℕ) (hp : p ∈ T) : p < Y ∧ D ∣ p + 1 :=
    ⟨(hS p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  calc
    _ = ∑ p ∈ S, goodPrimeError D Y H A a J B p * Real.log p := by
      symm
      apply sum_subset (filter_subset _ _)
      intro p hp hps
      have hy : Y ≤ p := le_of_not_gt (fun h => hps (mem_filter.mpr ⟨hp, h⟩))
      rw [goodPrimeError_of_ge hy, zero_mul]
    _ = A * a * (∑ p ∈ T, Real.log p / (p - 1 : ℝ)) +
        A * J * (∑ p ∈ S, (Nat.log p Y : ℝ) * Real.log p) +
        B * (∑ p ∈ S, (1 + Real.logb p H) * Real.log p) := by
      unfold T
      rw [sum_filter (fun p => D ∣ p + 1), mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      simp only [goodPrimeError, (hS p hp).1, ↓reduceIte]
      split <;> ring
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (progression_log_sum_le hD hY T hT) (mul_nonneg hA ha))
      (mul_le_mul_of_nonneg_left (prime_power_log_sum_le S hS) (mul_nonneg hA hJ)))
      (mul_le_mul_of_nonneg_left (factorial_log_sum_le hH S hS) hB)

/-- The finite sum agrees with the full sum over an arbitrary set of exits
as soon as all and only the strictly contributing exponents are retained. -/
theorem exitGain_eq_tsum {p Y : ℕ} (hY : 1 ≤ Y)
    (exit : ℕ → Prop) [DecidablePred exit] {S : Finset ℕ}
    (hS : ∀ h, h ∈ S ↔ 0 < h ∧ exit h ∧ p ^ h < Y) :
    exitGain p Y S = ∑' h : ℕ, if 0 < h ∧ exit h then
      max ((p : ℝ)⁻¹ ^ h - (Y : ℝ)⁻¹) 0 else 0 := by
  rw [tsum_eq_sum (s := S)]
  · apply sum_congr rfl
    intro h hh
    simp [((hS h).mp hh).1, ((hS h).mp hh).2.1]
  intro h hh
  split
  · rename_i hx
    have hpow : Y ≤ p ^ h := le_of_not_gt fun he => hh ((hS h).mpr ⟨hx.1, hx.2, he⟩)
    rw [inv_pow, max_eq_right]
    exact sub_nonpos.mpr (inv_anti₀ (by exact_mod_cast hY) (by exact_mod_cast hpow))
  · rfl

/-- The finite support required by `exitGain_eq_tsum` always exists. -/
theorem exists_exit_cutoff {p : ℕ} (hp : 1 < p) (Y : ℕ) (exit : ℕ → Prop) :
    ∃ S : Finset ℕ, ∀ h, h ∈ S ↔ 0 < h ∧ exit h ∧ p ^ h < Y := by
  classical
  refine ⟨(Ioc 0 (Nat.log p Y)).filter (fun h => exit h ∧ p ^ h < Y), ?_⟩
  intro h
  rw [mem_filter, mem_Ioc]
  exact ⟨fun hs => ⟨hs.1.1, hs.2⟩, fun hs =>
    ⟨⟨hs.1, Nat.le_log_of_pow_le hp hs.2.2.le⟩, hs.2⟩⟩

/-- Arithmetic part of the single-edge deduction in Section 8.
The two geometric inputs are the integral lower bound `hint` and the
single-edge Schur estimate `hschur` when all the targets are short.
`hlong` expresses the action on the common cyclotomic label. The resulting
error does not depend on the set of exits, the targets, or the label. -/
theorem single_edge_of_schur {ι : Type*} {p k Y H : ℕ} {a J B v : ℝ}
    (hp : p.Prime) (hk : 2 ≤ k) (hH : 1 ≤ H)
    (ha : 0 ≤ a) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (marks : Finset ι) (S : Finset ℕ) (hS : ∀ h ∈ S, 0 < h ∧ p ^ h < Y)
    (long : ι → ℕ → Prop) (C : ι → ℕ → ℝ)
    (hC : ∀ i ∈ marks, ∀ h ∈ S, C i h ≤ a / (Y : ℝ) + J)
    (hlong : ∀ i ∈ marks, ∀ h ∈ S, long i h →
      ∃ t : ZMod (2 ^ k), IsUnit t ∧ -(p : ZMod (2 ^ k)) ^ h * t = t)
    (hint : 0 ≤ v)
    (hschur : (∀ i ∈ marks, ∀ h ∈ S, ¬ long i h) →
      (∑ i ∈ marks, ∑ h ∈ S, (a * (p : ℝ)⁻¹ ^ h - C i h)) -
        B * (1 + Real.logb p H) ≤ v) :
    marks.card * a * exitGain p Y S -
      goodPrimeError (2 ^ k) Y H marks.card a J B p ≤ v := by
  by_cases hy : p < Y
  · simp only [goodPrimeError, hy, ↓reduceIte]
    by_cases hd : 2 ^ k ∣ p + 1
    · simp only [hd, ↓reduceIte]
      have hG := exitGain_le (Y := Y) hp.one_lt (S := S)
        (fun h => (Nat.lt_irrefl 0) (hS 0 h).1)
      have hu := mul_le_mul_of_nonneg_left hG (mul_nonneg (Nat.cast_nonneg marks.card) ha)
      rw [← mul_div_assoc, mul_one] at hu
      have hlog := Real.logb_nonneg (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
        (show (1 : ℝ) ≤ H by exact_mod_cast hH)
      have hcost : 0 ≤ (marks.card : ℝ) * J * Nat.log p Y + B * (1 + Real.logb p H) :=
        by positivity
      linarith
    simp only [hd, ↓reduceIte, zero_add]
    have hshort : ∀ i ∈ marks, ∀ h ∈ S, ¬ long i h := by
      intro i hi h hh hl
      obtain ⟨t, ht, he⟩ := hlong i hi h hh hl
      exact hd (progression_of_long_exit hk ht he).2
    have heach (i : ι) (hi : i ∈ marks) :
        a * exitGain p Y S - J * Nat.log p Y ≤
          ∑ h ∈ S, (a * (p : ℝ)⁻¹ ^ h - C i h) := by
      have hcard : (S.card : ℝ) ≤ Nat.log p Y := by
        exact_mod_cast card_exits_le_log hp.one_lt hS
      calc
        _ ≤ a * exitGain p Y S - J * S.card :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hcard hJ) _
        _ = ∑ h ∈ S, (a * max ((p : ℝ)⁻¹ ^ h - (Y : ℝ)⁻¹) 0 - J) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, exitGain, mul_sum, mul_comm J]
        _ ≤ _ := by
          apply sum_le_sum
          intro h hh
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
          have hiel : (Y : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ ^ h := by
            rw [inv_pow]
            exact inv_anti₀ (by positivity) (by exact_mod_cast (hS h hh).2.le)
          rw [max_eq_left (sub_nonneg.mpr hiel)]
          have hC' := hC i hi h hh
          rw [div_eq_mul_inv] at hC'
          linarith
    have hsum := sum_le_sum heach
    rw [sum_const, nsmul_eq_mul] at hsum
    linarith [hschur hshort]
  have hnil : S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro h hh
    exact hy ((Nat.le_self_pow (hS h hh).1.ne' p).trans_lt (hS h hh).2)
  simpa [exitGain, hnil, goodPrimeError, hy] using hint

end Colmez
