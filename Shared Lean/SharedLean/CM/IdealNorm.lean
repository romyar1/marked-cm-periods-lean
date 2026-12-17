import SharedLean.CM.IdealGenerator

/-!
# The degree identity at a rational prime

The auxiliary integers clearing a norm quotient can both be chosen
prime to the specified rational prime, even if the prime is ramified
and divides the original ideal.
-/
noncomputable section
open NumberField Module
namespace SharedLean.CM
variable {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} {p : ℕ}

theorem integer_ideal_prime_to (hp : p.Prime) {m : ℤ} (hm : ¬(p : ℤ) ∣ m) :
    ¬p ∣ (Ideal.span {(m : 𝓞 K)}).absNorm := by
  rw [Ideal.absNorm_span_singleton,← eq_intCast (algebraMap ℤ (𝓞 K)) m,Algebra.norm_algebraMap,
    Int.natAbs_pow]
  intro h
  exact hm (Int.natAbs_dvd_natAbs.mp (by simpa using hp.dvd_of_dvd_pow h))

theorem signed_norm_multiplier {c : ℤ} {a b d : ℕ} (h : c.natAbs * a = b * d)
    (ha : ¬p ∣ a) : ∃ z : ℤ, ¬(p : ℤ) ∣ z ∧ z * c = (b : ℤ) * d := by
  have h' : |c| * a = (b : ℤ) * d := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc,mul_comm] at h'
    exact ⟨a,mt Int.natCast_dvd_natCast.mp ha,h'⟩
  rw [abs_of_nonpos hc,neg_mul,mul_comm c,← neg_mul] at h'
  exact ⟨-(a : ℤ),by simpa only [Int.dvd_neg,Int.natCast_dvd_natCast] using ha,h'⟩

theorem prime_to_norm (hp : p.Prime) {m : ℤ} (hm : ¬(p : ℤ) ∣ m)
    {u : Dual (𝓞 K) I} {x : I} (hu : u x = (m : 𝓞 K)) :
    ∃ a b : ℤ, ¬(p : ℤ) ∣ a ∧ ¬(p : ℤ) ∣ b ∧
      (a : ℚ) * Algebra.norm ℚ (x.val : K) = b * I.absNorm := by
  have he := congrArg Ideal.absNorm (dual_image_ideal u x)
  rw [map_mul,map_mul,Ideal.absNorm_span_singleton,hu] at he
  have hb := integer_ideal_prime_to (K := K) hp hm
  have ha : ¬p ∣ Ideal.absNorm (LinearMap.range u) := by
    have hs : Ideal.span {(m : 𝓞 K)} ≤ LinearMap.range u :=
      (Ideal.span_singleton_le_iff_mem _).mpr ⟨x,hu⟩
    exact fun h => hb (h.trans (Ideal.absNorm_dvd_absNorm_of_le hs))
  obtain ⟨a,ha',he'⟩ := signed_norm_multiplier he ha
  refine ⟨a,(Ideal.span {(m : 𝓞 K)}).absNorm,ha',mt Int.natCast_dvd_natCast.mp hb,?_⟩
  rw [← Algebra.coe_norm_int]
  exact_mod_cast he'

end SharedLean.CM
