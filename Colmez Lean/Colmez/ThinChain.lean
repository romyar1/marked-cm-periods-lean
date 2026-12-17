import Colmez.ThinPrimes
import Colmez.ThinUltra
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Conjugated Frobenius exits and the expanded upper chain

Section 3 descends a collision of cyclotomic labels to a congruence.
Section 8 uses it to sum the single-edge Schur estimates in the integral
gauge. The statements below keep the local Schur estimate and the
existence of an integral expansion as separate geometric inputs.
-/

namespace Colmez

/-- Frobenius and complex conjugation on an individual root of unity.
The assumption on Frobenius is needed only at the original root. -/
theorem frobenius_exit_dvd {K : Type*} [Field K] {p h d : ℕ} {z : K}
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) (σ c : K →+* K) (hf : σ z = z ^ p)
    (hc : c z = z⁻¹) (he : c (σ^[h] z) = z) : d ∣ p ^ h + 1 := by
  have hiter (n : ℕ) : σ^[n] z = z ^ (p ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hf, ← pow_mul, pow_succ']
  rw [hiter, map_pow, hc, inv_pow] at he
  apply hz.dvd_of_pow_eq_one
  rw [pow_succ, inv_eq_iff_eq_inv.mp he, inv_mul_cancel₀ (hz.ne_zero hd.ne')]

/-- Two marks agree on `ζ` of order `QD`. If a conjugated Frobenius
power carries the first mark to the second, the prime lies in the
progression `-1` modulo `D`. -/
theorem long_exit_of_primitive_root {E K : Type*} [Field E] [Field K]
    {p h Q k : ℕ} (hQ : 0 < Q) (hk : 2 ≤ k)
    {ζ : E} (hz : IsPrimitiveRoot ζ (Q * 2 ^ k))
    (τ τ' : E →+* K) (σ c : K →+* K)
    (hf : σ (τ ζ) = (τ ζ) ^ p) (hc : c (τ ζ) = (τ ζ)⁻¹)
    (hlabel : τ' ζ = τ ζ) (he : c (σ^[h] (τ ζ)) = τ' ζ) :
    Q * 2 ^ k ∣ p ^ h + 1 ∧ Odd h ∧ 2 ^ k ∣ p + 1 := by
  have hd := frobenius_exit_dvd (by positivity : 0 < Q * 2 ^ k)
    (hz.map_of_injective τ.injective) σ c hf hc (he.trans hlabel)
  exact ⟨hd, (two_pow_dvd_pow_add_one_iff hk).mp ((dvd_mul_left _ Q).trans hd)⟩

/-- The pointwise good-prime estimate on a finite expansion. The term
index includes class tuples, translates and intermediate coordinates.
`C e i h` counts the short columns at the target on edge `e`. The
Schur input need only bound nonzero entries. -/
theorem goodPrimeChain_of_schur {K ι T : Type*} [NormedField K] [IsUltrametricDist K]
    {p k Y H m : ℕ} {a J B : ℝ} (hp : p.Prime) (hk : 2 ≤ k) (hH : 1 ≤ H)
    (ha : 0 ≤ a) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (marks : Finset ι) (S : Finset ℕ) (hS : ∀ h ∈ S, 0 < h ∧ p ^ h < Y)
    (long : ι → ℕ → Prop) (C : Fin m → ι → ℕ → ℝ)
    (hC : ∀ e, ∀ i ∈ marks, ∀ h ∈ S, C e i h ≤ a / (Y : ℝ) + J)
    (hlong : ∀ i ∈ marks, ∀ h ∈ S, long i h → 2 ^ k ∣ p ^ h + 1)
    (terms : Finset T) (coeff : T → K) (entry : T → Fin m → K)
    (hcoeff : ∀ t ∈ terms, ‖coeff t‖ ≤ 1)
    (hint : ∀ t ∈ terms, ∀ e, ‖entry t e‖ ≤ 1)
    (hschur : (∀ i ∈ marks, ∀ h ∈ S, ¬ long i h) →
      ∀ t ∈ terms, ∀ e, entry t e ≠ 0 →
      (∑ i ∈ marks, ∑ h ∈ S, (a * (p : ℝ)⁻¹ ^ h - C e i h)) -
        B * (1 + Real.logb p H) ≤ -Real.logb p ‖entry t e‖) :
    ‖∑ t ∈ terms, coeff t * ∏ e, entry t e‖ ≤
      (p : ℝ) ^ (-(m * (marks.card * a * exitGain p Y S -
        goodPrimeError (2 ^ k) Y H marks.card a J B p))) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp'
  apply ultra_chain_rpow_le terms coeff entry hp0 hcoeff
  intro t ht e
  by_cases h0 : entry t e = 0
  · rw [h0, norm_zero]
    positivity
  have hnorm := norm_pos_iff.mpr h0
  rw [← Real.logb_le_iff_le_rpow hp' hnorm, ← neg_le_neg_iff, neg_neg]
  apply single_edge_of_schur hp hk hH ha hJ hB marks S hS long (C e) (hC e)
  · intro i hi h hh hl
    have hd := (ZMod.natCast_eq_zero_iff _ _).mpr (hlong i hi h hh hl)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, ← eq_neg_iff_add_eq_zero] at hd
    exact ⟨1, isUnit_one, by rw [hd, neg_neg, one_mul]⟩
  · rw [neg_nonneg]
    simpa using Real.logb_le_logb_of_le hp' hnorm (hint t ht e)
  · exact fun hs => hschur hs t ht e h0

end Colmez
