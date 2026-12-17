import ColmezArithmetic.Symbol
import SharedLean.CM.Discriminant
import Mathlib.Data.Nat.Factorization.Defs

/-!
# Recovering a real equality from local rational powers

The powers and rational ratios may change with p. Cross-multiplication
compares their prime exponents to those of a single fixed ratio. We
also record the normalized degree of the relative different after an
arbitrary extension of the field of definition.
-/
noncomputable section
open NumberField SharedLean.CM
namespace Colmez.TraceColumn

theorem eq_one {x : ℝ} (hx : 0 < x)
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 0 < n ∧ ∃ a b : ℕ, ¬p ∣ a ∧ ¬p ∣ b ∧
      x ^ n * (a : ℝ) = (b : ℝ)) : x = 1 := by
  obtain ⟨n,hn,a,b,ha,hb,e⟩ := h 2 Nat.prime_two
  have ha0 : a ≠ 0 := fun he => ha (he ▸ dvd_zero _)
  have hb0 : b ≠ 0 := fun he => hb (he ▸ dvd_zero _)
  have hab : a = b := by
    apply Nat.eq_of_factorization_eq ha0 hb0
    intro p
    by_cases hp : p.Prime
    · obtain ⟨m,hm,c,d,hc,hd,t⟩ := h p hp
      have hc0 : c ≠ 0 := fun he => hc (he ▸ dvd_zero _)
      have hd0 : d ≠ 0 := fun he => hd (he ▸ dvd_zero _)
      have ee : a ^ m * d ^ n = b ^ m * c ^ n := by
        have ee' : (a : ℝ) ^ m * (d : ℝ) ^ n = (b : ℝ) ^ m * (c : ℝ) ^ n := by
          rw [← t,← e,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm m n]
          ring
        exact_mod_cast ee'
      have he := congrArg (fun z : ℕ => z.factorization p) ee
      simp only [Nat.factorization_mul (pow_ne_zero m ha0) (pow_ne_zero n hd0),
        Nat.factorization_mul (pow_ne_zero m hb0) (pow_ne_zero n hc0),
        Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hc,Nat.factorization_eq_zero_of_not_dvd hd,
        mul_zero,add_zero] at he
      exact Nat.mul_left_cancel hm he
    · rw [Nat.factorization_eq_zero_of_not_prime a hp,Nat.factorization_eq_zero_of_not_prime b hp]
  apply (pow_eq_one_iff_of_nonneg hx.le hn.ne').mp
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr ha0 : (a : ℝ) ≠ 0)
  rw [e,one_mul,hab]

theorem log_different (E : Type) [Field E] [NumberField E]
    {B L : Type} [Field B] [NumberField B] [Algebra E B] [Field L] [NumberField L]
    (τ : B →ₐ[ℚ] L) :
    idealLog ((differentIdeal (𝓞 E) (𝓞 B)).map (integralLabel τ)) =
      Real.log (rootDiscr B / rootDiscr E) := by
  rw [idealLog_map,log_rootDiscr_ratio]
  rfl

end Colmez.TraceColumn
