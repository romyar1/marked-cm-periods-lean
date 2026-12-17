import Colmez.ScalesErrors

/-!
# The finite loss with the actual partition of rational primes

For every large scale we charge the fixed primes dividing Q and the
remaining primes up to the cutoff. This supplies the error in the
determinant estimate from the individual entry losses alone.
-/
noncomputable section
open Filter Real Finset
namespace Colmez.Scales

def fixedLoss (Q n x f : ℕ) (c : ℕ → ℝ) (p : ℕ) : ℝ :=
  c p * f * (k x * (o Q x : ℝ) + x ^ n) +
    (f : ℝ) * rankMax x ^ 3 * (1 + logb p (boxes Q f x))

def variableLoss (Q x f p : ℕ) : ℝ :=
  goodPrimeError (D x) (Y x) (boxes Q f x) (A x) (a Q x) ((x : ℝ) ^ 60)
    ((f : ℝ) * rankMax x ^ 3) p

def entryLoss (Q n x f : ℕ) (c : ℕ → ℝ) (p : ℕ) : ℝ :=
  m x * (if p ∣ Q then fixedLoss Q n x f c p else variableLoss Q x f p)

def primeLoss (Q n x f : ℕ) (c : ℕ → ℝ) : ℝ :=
  2 * ∑ p ∈ Nat.primesLE (Y x), entryLoss Q n x f c p * log p

variable {Q n x f : ℕ} {c : ℕ → ℝ}

theorem primeLoss_nonneg (hQ : 0 < Q) (hc : ∀ p ∈ Q.primeFactors, 0 ≤ c p) :
    0 ≤ primeLoss Q n x f c := by
  have hb : 1 ≤ boxes Q f x := by unfold boxes; omega
  refine mul_nonneg (by norm_num) (sum_nonneg fun p hp => ?_)
  have hh := (Nat.mem_primesLE.mp hp).2
  have hp' : (1 : ℝ) < p := by exact_mod_cast hh.one_lt
  have hl := Real.logb_nonneg hp' (show (1 : ℝ) ≤ boxes Q f x by exact_mod_cast hb)
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (log_nonneg hp'.le)
  split
  · rename_i hd
    have h := hc p (Nat.mem_primeFactors.mpr ⟨hh, hd, hQ.ne'⟩)
    unfold fixedLoss
    positivity
  · exact goodPrimeError_nonneg hh hb (by positivity) (by positivity) (by positivity) (by positivity)

theorem primeLoss_eq (hQ : 0 < Q) (hY : Q ≤ Y x)
    {w : ImageWindow} (hm : w.m = m x) (hA : w.A = A x) (ho : w.o = o Q x)
    (ha : w.a = a Q x) (hy : w.Y = Y x) :
    primeLoss Q n x f c =
      goodErrors Q x f w ((Nat.primesLE (Y x)).filter fun p => ¬ p ∣ Q) +
      fixedErrors Q n x f w Q.primeFactors c := by
  have he : ((Nat.primesLE (Y x)).filter fun p => p ∣ Q) = Q.primeFactors := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hQ.ne'⟩, fun h =>
      ⟨⟨(Nat.le_of_dvd hQ h.2.1).trans hY, h.1⟩, h.2.1⟩⟩
  rw [primeLoss, ← sum_filter_add_sum_filter_not (Nat.primesLE (Y x)) (fun p => p ∣ Q),
    he, mul_add, add_comm]
  congr 1
  · rw [goodErrors, hm, hy, hA, ha]
    refine congrArg (fun z : ℝ => 2 * z) (sum_congr rfl fun p hp => ?_)
    simp only [entryLoss, (mem_filter.mp hp).2, ↓reduceIte, variableLoss]
  · rw [fixedErrors, hm, ho, mul_assoc, mul_sum (s := Q.primeFactors) (a := (m x : ℝ))]
    refine congrArg (fun z : ℝ => 2 * z) (sum_congr rfl fun p hp => ?_)
    simp only [entryLoss, (Nat.mem_primeFactors.mp hp).2.1, ↓reduceIte, fixedLoss, mul_assoc]

/-- The finite bound in the evaluation window without a separate
hypothesis on the sum of local errors. -/
theorem primeLoss_bound {C : ℝ} (hQ : 0 < Q) (hn : 61 ≤ n)
    (hc : ∀ p ∈ Q.primeFactors, 0 ≤ c p) (hC : 6 + fixedConstant Q.primeFactors c ≤ C) :
    ∀ᶠ x : ℕ in atTop, ∀ f : ℕ, A x ≤ f → 1 ≤ f → (f : ℝ) ≤ C * T x →
      |primeLoss Q n x f c| ≤ C * ((m x : ℝ) * A x * a Q x * ((1 + log (Y x)) ^ 2 / D x) +
        (m x : ℝ) * f * x ^ n * ((o Q x : ℝ) + Y x)) := by
  have hp := fun p h => (Nat.mem_primeFactors.mp (show p ∈ Q.primeFactors from h)).1
  filter_upwards [finite_allowance hQ hn hp hc hC, tendsto_Y.eventually (eventually_ge_atTop Q)]
    with x h hy f hAf hf hft
  let w : ImageWindow := ⟨a Q x, Y x, m x, A x, o Q x, 0, 0, 0, 0, 0, 0, 0,
    primeLoss Q n x f c, 0⟩
  refine h w f ((Nat.primesLE (Y x)).filter fun p => ¬ p ∣ Q) hf hft (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Y_pos x) (Nat.cast_nonneg _) (Nat.cast_le.mpr hAf)
    (fun _ ht => (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2) ?_
  rw [show w.finiteError = primeLoss Q n x f c from rfl, abs_of_nonneg (primeLoss_nonneg hQ hc)]
  exact (primeLoss_eq hQ hy (w := w) rfl rfl rfl rfl rfl).le

end Colmez.Scales
