import ColmezArithmetic.SeparationExitLocal

/-!
# Rationality and realization of the original Cartier radii

The Frobenius orbit description gives periodicity of the full counts
even in the presence of wild ramification. The geometric sum is then
rational, so the required scaling element exists in the p-adic field.
-/

noncomputable section
namespace Colmez.Local.Fixed

open New NumberField Finset
open scoped Classical Pointwise

set_option maxHeartbeats 500000 in
theorem periodic_sum {f : ℕ → ℚ} {q : ℚ} {s : ℝ} {m : ℕ} (hm : 0 < m)
    (hq : 0 ≤ (q : ℝ)) (hq' : (q : ℝ) < 1) (hf : ∀ i, f (i + m) = f i)
    (hs : HasSum (fun n => (f n : ℝ) * (q : ℝ) ^ n) s) : ∃ a : ℚ, (a : ℝ) = s := by
  have htail : HasSum (fun n => (f (n + m) : ℝ) * (q : ℝ) ^ (n + m)) (s * (q : ℝ) ^ m) := by
    refine (hs.mul_right _).congr_fun fun n => ?_
    rw [hf, pow_add, mul_assoc]
  have he := (hasSum_nat_add_iff (f := fun n => (f n : ℝ) * (q : ℝ) ^ n) m).mp htail
  have h := hs.unique he
  refine ⟨(∑ i ∈ range m, f i * q ^ i) / (1 - q ^ m), ?_⟩
  push_cast
  rw [div_eq_iff (sub_ne_zero.mpr (pow_lt_one₀ hq hq' hm.ne').ne')]
  rw [mul_sub, mul_one, eq_sub_iff_add_eq']
  exact h.symm

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    (S : Set (E →ₐ[ℚ] K)) (τ : E →ₐ[ℚ] K) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val)

theorem fiber_period (n : ℕ) :
    residueFiber τ p ι (n + Fintype.card (K ≃ₐ[ℚ] K)) = residueFiber τ p ι n := by
  ext ρ
  let v := padicPrimeLift p ι
  rw [v.mem_residueFiber_iff τ ρ ι 1 (one_smul _ _) _,
    v.mem_residueFiber_iff τ ρ ι 1 (one_smul _ _) _, pow_add, pow_card_eq_one, mul_one]

theorem rational_radius : ∃ a : ℚ, (a : ℝ) = residueRadius S τ p ι := by
  let d := (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.ramificationIdx ℤ
  let f : ℕ → ℚ := fun n => (residueMarked S τ p ι (n + 1) : ℚ) / d * (p.val : ℚ)⁻¹
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  refine periodic_sum (f := f) (q := (p.val : ℚ)⁻¹)
    (Fintype.card_pos (α := K ≃ₐ[ℚ] K)) (by positivity) (by
      push_cast; exact inv_lt_one_of_one_lt₀ hp) ?_ ?_
  · intro n
    unfold f residueMarked
    rw [Nat.add_right_comm n _ 1, fiber_period]
  · refine (residueRadius_hasSum S τ p ι).congr_fun fun n => ?_
    unfold f d
    push_cast
    rw [pow_succ', mul_assoc]

theorem exists_scale (a : ℚ) : ∃ r : ℂ_[p.val], ‖r‖ = (p.val : ℝ) ^ (-(a : ℝ)) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val : ℂ_[p.val]) ^ a.num) a.den_pos
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  refine ⟨r, (pow_left_inj₀ (norm_nonneg _) (by positivity) a.den_pos.ne').mp ?_⟩
  rw [← norm_pow, hr, norm_zpow, norm_p_eq_inv, ← Real.rpow_mul_natCast hp.le,
    neg_mul, Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast a.den_pos.ne'),
    Real.rpow_neg hp.le, Real.rpow_intCast, inv_zpow]

theorem exists_radius_scale :
    ∃ r : ℂ_[p.val], ‖r‖ = (p.val : ℝ) ^ (-residueRadius S τ p ι) := by
  obtain ⟨a,ha⟩ := rational_radius S τ p ι
  rw [← ha]
  exact exists_scale p a

end Colmez.Local.Fixed
