import ColmezArithmetic.SeparationTower

/-!
# Pairing the prime factors of a conjugation-invariant ideal

We work in the full ring of integers, with no principality assumption.
An invariant ideal with separated support factors as J times its conjugate.
The proof removes one pair of maximal ideals at a time.
-/

noncomputable section
open NumberField New SharedLean.CM FractionalIdeal
open scoped Classical Pointwise nonZeroDivisors
namespace Colmez

variable {E : Type} [Field E] [CMType E]

local notation "Fr" => FractionalIdeal (𝓞 E)⁰ E

private theorem conjugate_mem_one {x : E} (h : x ∈ (1 : Fr)) : star x ∈ (1 : Fr) := by
  obtain ⟨a, rfl⟩ := (mem_one_iff _).mp h
  exact (mem_one_iff _).mpr ⟨star a, coe_star_ringOfIntegers a⟩

private theorem conjugate_mem_dual {y : E}
    (hy : y ∈ dual ℤ ℚ (1 : Fr)) : star y ∈ dual ℤ ℚ (1 : Fr) := by
  rw [mem_dual one_ne_zero] at hy ⊢
  intro z hz
  have h := hy (star z) (conjugate_mem_one hz)
  rw [Algebra.traceForm_apply] at h ⊢
  have he := Algebra.trace_eq_of_algEquiv (conjugation E).val (y * star z)
  change Algebra.trace ℚ E (star (y * star z)) = _ at he
  rw [star_mul, star_star, mul_comm z] at he
  rwa [he]

private theorem different_mem {x : 𝓞 E} :
    x ∈ differentIdeal ℤ (𝓞 E) ↔
      ∀ y ∈ dual ℤ ℚ (1 : Fr), (x : E) * y ∈ (1 : Fr) := by
  have he : (x : E) ∈ ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : Fr) ↔
      x ∈ differentIdeal ℤ (𝓞 E) := by
    rw [mem_coeIdeal]
    exact ⟨fun ⟨a, ha, e⟩ => (RingOfIntegers.coe_injective e) ▸ ha, fun h => ⟨x, h, rfl⟩⟩
  rw [← he, coeIdeal_differentIdeal ℤ ℚ E, mem_inv_iff (dual_ne_zero _ _ one_ne_zero)]

/-- Invariance of the different, by trace invariance under conjugation. -/
theorem conjugate_different (E : Type) [Field E] [CMType E] :
    (conjugation E).val • differentIdeal ℤ (𝓞 E) = differentIdeal ℤ (𝓞 E) := by
  have hm {x : 𝓞 E} (h : x ∈ differentIdeal ℤ (𝓞 E)) :
      (conjugation E).val • x ∈ differentIdeal ℤ (𝓞 E) := by
    rw [different_mem] at h ⊢
    intro y hy
    have ht := conjugate_mem_one (h (star y) (conjugate_mem_dual hy))
    rw [star_mul, star_star, mul_comm] at ht
    exact ht
  have hinv : (conjugation E).val⁻¹ = (conjugation E).val :=
    inv_eq_of_mul_eq_one_left (conjugation E).sq
  apply Ideal.ext
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hinv]
  exact ⟨fun h => by simpa only [← mul_smul, (conjugation E).sq, one_smul] using hm h, hm⟩

omit [CMType E] in
/-- A prime ideal containing a positive rational integer lies over one
of its prime divisors. -/
theorem exists_prime_below {P : Ideal (𝓞 E)} (hP : P.IsPrime) {m : ℕ}
    (hm : m ≠ 0) (h : (m : 𝓞 E) ∈ P) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ P.LiesOver (Ideal.span {(p : ℤ)}) := by
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => rw [Nat.cast_one] at h; exact (hP.one_notMem h).elim
  | prime p hp =>
    have hp' := Nat.prime_iff_prime_int.mp hp
    have hmax := (Ideal.isPrime_span_singleton_of_prime hp').isMaximal
      (mt Ideal.span_singleton_eq_bot.mp hp'.ne_zero)
    refine ⟨p, hp, dvd_refl _, ⟨hmax.eq_of_le (Ideal.IsPrime.under ℤ P).ne_top ?_⟩⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
    simpa using h
  | mul a b ha hb =>
    rw [Nat.cast_mul] at h
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨p, hp, hd, ho⟩ := ha (left_ne_zero_of_mul hm) h
      exact ⟨p, hp, hd.mul_right b, ho⟩
    · obtain ⟨p, hp, hd, ho⟩ := hb (right_ne_zero_of_mul hm) h
      exact ⟨p, hp, hd.mul_left a, ho⟩

/-- A stable ideal supported on conjugate pairs is a norm of ideals. -/
theorem pair_ideal (A : Ideal (𝓞 E)) (hA : A ≠ ⊥) (hs : (conjugation E).val • A = A)
    (hsep : ∀ P : Ideal (𝓞 E), P.IsPrime → A ≤ P → (conjugation E).val • P ≠ P) :
    ∃ J : Ideal (𝓞 E), A = J * ((conjugation E).val • J) := by
  by_cases ht : A = ⊤
  · exact ⟨1, by rw [smul_one, mul_one, Ideal.one_eq_top, ht]⟩
  obtain ⟨P, hP, hp⟩ := Ideal.exists_le_maximal A ht
  have hp' : A ≤ (conjugation E).val • P :=
    hs ▸ (Ideal.pointwise_smul_le_pointwise_smul_iff (a := (conjugation E).val)).mpr hp
  have hQ : ((conjugation E).val • P).IsMaximal := (Ideal.IsPrime.smul (conjugation E).val (I := P)).isMaximal
    (fun he => hA (le_bot_iff.mp (hp'.trans_eq he)))
  have hcop := Ideal.isCoprime_of_isMaximal (hsep P hP.isPrime hp).symm
  obtain ⟨R, hR⟩ := hcop.mul_dvd (Ideal.dvd_iff_le.mpr hp) (Ideal.dvd_iff_le.mpr hp')
  have hne : P * ((conjugation E).val • P) ≠ 0 := left_ne_zero_of_mul (hR ▸ hA : P * ((conjugation E).val • P) * R ≠ 0)
  have hr : R ≠ ⊥ := right_ne_zero_of_mul (hR ▸ hA : P * ((conjugation E).val • P) * R ≠ 0)
  have hi : (conjugation E).val • R = R := by
    rw [hR, smul_mul', smul_mul', ← mul_smul, (conjugation E).sq, one_smul,
      mul_comm ((conjugation E).val • P) P] at hs
    exact mul_left_cancel₀ hne hs
  have hle : A ≤ R := by rw [hR]; exact Ideal.mul_le_right
  have hlt : R.absNorm < A.absNorm := by
    have hnt : P * ((conjugation E).val • P) ≠ ⊤ := fun he =>
      hP.isPrime.ne_top (top_unique (he ▸ (Ideal.mul_le_left : P * ((conjugation E).val • P) ≤ P)))
    have h₀ := mt Ideal.absNorm_eq_zero_iff.mp hne
    have h₁ := mt Ideal.absNorm_eq_one_iff.mp hnt
    rw [hR, map_mul]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hr))
      (by omega)
  obtain ⟨J, hj⟩ := pair_ideal R hr hi fun Q hq h => hsep Q hq (hle.trans h)
  refine ⟨P * J, ?_⟩
  rw [hR, hj, smul_mul']
  ac_rfl
termination_by A.absNorm

end Colmez
