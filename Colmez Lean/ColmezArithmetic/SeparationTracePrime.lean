import ColmezArithmetic.RectLocal

/-!
# Passing from the tangent norms to the global induction formula

Extension of the field of definition may depend on p. The degree of
that field clears both normalized logarithms, producing a p-unit ratio
at each prime. All these ratios measure powers of the same real number.
-/
noncomputable section
open NumberField SharedLean.CM Module
namespace Colmez.Rect

def AtPrime (p : ℕ) (y : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a b : ℝ, PrimeNorm p a ∧ PrimeNorm p b ∧
    (n : ℝ) * y = Real.log a - Real.log b

theorem eq_zero_of_atPrime {y : ℝ} (h : ∀ p : ℕ, p.Prime → AtPrime p y) : y = 0 := by
  apply Real.exp_injective
  rw [Real.exp_zero]
  apply TraceColumn.eq_one (Real.exp_pos y)
  intro p hp
  obtain ⟨n,hn,_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,e⟩ := h p hp
  have ha' : 0 < a := Nat.pos_of_ne_zero fun he => ha (he ▸ dvd_zero _)
  have hb' : 0 < b := Nat.pos_of_ne_zero fun he => hb (he ▸ dvd_zero _)
  refine ⟨n,hn,b,a,hb,ha,?_⟩
  rw [← Real.exp_nat_mul,e,Real.exp_sub,Real.exp_log (by positivity : 0 < (a : ℝ)),
    Real.exp_log (by positivity : 0 < (b : ℝ)),div_mul_cancel₀ _ (by positivity)]

private theorem primeNorm_ne {p : ℕ} {x : ℝ} (h : PrimeNorm p x) : x ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  exact Nat.cast_ne_zero.mpr fun he => ha (he ▸ dvd_zero _)

theorem atPrime_of_norms (E : Type) [Field E] [NumberField E]
    {B L : Type} [Field B] [NumberField B] [Algebra E B] [Field L] [NumberField L]
    (τ : B →ₐ[ℚ] L) {p : ℕ} (hp : p.Prime) {H : ℝ} {c c' : L}
    (h : H = (Real.log (absNorm c) - Real.log (absNorm c')) / finrank ℚ L)
    (hc : PrimeNorm p (absNorm c))
    (hc' : ∃ m : ℕ, ¬ p ∣ m ∧ PrimeNorm p (absNorm c' *
      (((Ideal.map (integralLabel τ) (differentIdeal (𝓞 E) (𝓞 B))).absNorm : ℝ) * m))) :
    AtPrime p (H - Real.log (rootDiscr B / rootDiscr E)) := by
  obtain ⟨m,hm,hm'⟩ := hc'
  have hn := primeNorm_ne hm'
  have hd := left_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have hm0 := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  refine ⟨finrank ℚ L,finrank_pos,absNorm c * m,_,?_,hm',?_⟩
  · obtain ⟨a,ha,he⟩ := hc
    exact ⟨a*m,fun e => (hp.dvd_mul.mp e).elim ha hm,by rw [he,Nat.cast_mul]⟩
  · have hdeg : (finrank ℚ L : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := L)).ne'
    rw [h,← TraceColumn.log_different E τ,idealLog,
      Real.log_mul (primeNorm_ne hc) hm0,Real.log_mul (left_ne_zero_of_mul hn)
        (right_ne_zero_of_mul hn),Real.log_mul hd hm0]
    field_simp
    ring

end Colmez.Rect
