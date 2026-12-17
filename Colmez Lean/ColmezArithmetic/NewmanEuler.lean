import ColmezArithmetic.NewmanRepresentation

/-!
# The Artin series on the half-plane of absolute convergence

The logarithm is given by its prime-power expansion. We prove absolute
convergence, differentiate the series, and extend the identity linearly.
No analytic continuation is used in this file.
-/

noncomputable section
open Finset Module ArithmeticFunction Filter Topology
open scoped Classical

namespace Colmez
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (D : FrobeniusData G)

/-- Prime-power coefficients of the logarithm of the Euler product. -/
def artinLogCoeff (ψ : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  if IsPrimePow n then ψ n.minFac (Nat.log n.minFac n) / (Nat.log n.minFac n : ℂ) else 0

theorem artinLogCoeff_prime_pow (ψ : ℕ → ℕ → ℂ) {p h : ℕ} (hp : p.Prime) (hh : 0 < h) :
    artinLogCoeff ψ (p ^ h) = ψ p h / h := by
  rw [artinLogCoeff, ite_eq_left ((isPrimePow_nat_iff _).mpr ⟨p, h, hp, hh, rfl⟩),
    hp.pow_minFac hh.ne', Nat.log_pow hp.one_lt]

theorem artinLogCoeff_character_prime_pow (ρ : Representation ℂ G V)
    (hD : D.Normalizes) {p h : ℕ} (hp : p.Prime) (hh : 0 < h) :
    artinLogCoeff (D.coeff ρ.character) (p ^ h) =
      LinearMap.trace ℂ _ (inertiaFrob ρ (D.inertia p) (hD p hp) ^ h) / h := by
  rw [artinLogCoeff_prime_pow _ hp hh, FrobeniusData.coeff, inertiaMean_eq_trace ρ _ (hD p hp)]

theorem logMul_artinLogCoeff (ψ : ℕ → ℕ → ℂ) :
    LSeries.logMul (artinLogCoeff ψ) = eulerCoeff ψ := by
  funext n
  by_cases hn : IsPrimePow n
  · obtain ⟨p, h, hp, hh, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [LSeries.logMul, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow,
      artinLogCoeff_prime_pow _ hp hh, eulerCoeff_prime_pow _ hp hh]
    push_cast
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  simp [LSeries.logMul, artinLogCoeff, hn, eulerCoeff, vonMangoldt_eq_zero_iff.mpr hn]

namespace FrobeniusData

/-- The Artin function on the open half-plane, defined by the exponential
of the absolutely convergent series for its logarithm. -/
def artinExp (u : G → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (LSeries (artinLogCoeff (D.coeff u)) s)

theorem artinLog_abscissa_le (u : G → ℂ) :
    LSeries.abscissaOfAbsConv (artinLogCoeff (D.coeff u)) ≤ ((1 : ℝ) : EReal) := by
  rw [← LSeries.abscissaOfAbsConv_logMul, logMul_artinLogCoeff]
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy => D.summable u hy

theorem artinLog_summable (u : G → ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (artinLogCoeff (D.coeff u)) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((D.artinLog_abscissa_le u).trans_lt (EReal.coe_lt_coe_iff.mpr hs))

theorem artinExp_logDeriv (u : G → ℂ) {s : ℂ} (hs : 1 < s.re) :
    deriv (D.artinExp u) s / D.artinExp u s = -LSeries (eulerCoeff (D.coeff u)) s := by
  have h := LSeries_hasDerivAt (s := s)
    ((D.artinLog_abscissa_le u).trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  rw [logMul_artinLogCoeff] at h
  unfold artinExp
  rw [h.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- The right side of the logarithmic derivative formula is linear in the
class function. This version acts on all functions on the finite group. -/
def eulerFunctional {s : ℂ} (hs : 1 < s.re) : Functional G where
  toFun u := LSeries (eulerCoeff (D.coeff u)) s
  map_add' u v := by
    rw [← LSeries_add (D.summable u hs) (D.summable v hs)]
    congr 1
    funext n
    simp [eulerCoeff, coeff, inertiaMean, sum_add_distrib, mul_add, add_mul]
  map_smul' a u := by
    change _ = a * _
    rw [← LSeries_smul]
    congr 1
    funext n
    simp only [eulerCoeff, coeff, inertiaMean, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    ring

/-- An extension agreeing with the prime-power exponential in its domain
of convergence has the required Euler expansion for its logarithmic derivative. -/
theorem logDeriv_of_eq_artinExp {u : G → ℂ} {L : ℂ → ℂ}
    (hL : ∀ z : ℂ, 1 < z.re → L z = D.artinExp u z) {s : ℂ} (hs : 1 < s.re) :
    deriv L s / L s = -D.eulerFunctional hs u := by
  have he : L =ᶠ[𝓝 s] D.artinExp u := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs]
      with z hz using hL z hz
  rw [he.deriv_eq, he.eq_of_nhds]
  exact D.artinExp_logDeriv u hs

end FrobeniusData
end Colmez
