import ColmezArithmetic.LineCharacter

/-!
# Induction of one-dimensional Artin Euler coefficients

The coefficient at p^n is the sum over the primes of the fixed field
whose residue degree divides n. This is a finite identity before
taking a logarithmic series or using any analytic continuation.
-/
noncomputable section
open SharedLean.Artin SharedLean.CM NumberField Finset IntermediateField IsDedekindDomain
open scoped Classical
namespace Colmez

section
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [IsGalois F K]
local notation "A" => (K ≃ₐ[F] K)

def HasLocalValues (χ : A →* ℂ) (ψ : Ideal (𝓞 F) → ℂ) : Prop :=
  ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → LocalLine χ w (ψ w)

theorem hasLocalValues_exists (χ : A →* ℂ) : ∃ ψ, HasLocalValues χ ψ := by
  have h (w : Ideal (𝓞 F)) : ∃ z, w.IsPrime → w ≠ ⊥ → LocalLine χ w z := by
    by_cases hw : w.IsPrime ∧ w ≠ ⊥
    · have := hw.1
      obtain ⟨z,hz⟩ := localLine_exists χ hw.2
      exact ⟨z,fun _ _ => hz⟩
    exact ⟨0,fun h h' => (hw ⟨h,h'⟩).elim⟩
  choose ψ hψ using h
  exact ⟨ψ,hψ⟩

def lineCoeff (ψ : Ideal (𝓞 F) → ℂ) (p n : ℕ) : ℂ :=
  ∑ w ∈ primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F), primeTerm w (ψ w) n

theorem sum_relative_line {χ : A →* ℂ} {ψ : Ideal (𝓞 F) → ℂ} (hv : HasLocalValues χ ψ)
    {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (∑ W ∈ primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
      (W.inertiaDeg ℤ : ℂ) * powerSum W (p ^ n) χ) = (Nat.card A : ℂ) * lineCoeff ψ p n := by
  have hi := Nat.prime_iff_prime_int.mp hp
  have hb : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hb
  rw [sum_primes_tower F hb, lineCoeff, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hw',ho⟩ := (mem_primesOverFinset_iff hb _).mp hw
  obtain ⟨W,hW,hWo,g,hg,he⟩ := hv w hw' (Ideal.ne_bot_of_liesOver_of_ne_bot hb w)
  rw [he]
  exact sum_relative_prime hp hn hg χ

end

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (H : Subgroup (K ≃ₐ[ℚ] K))

theorem induced_line_coeff (χ : H →* ℂ) {ψ : Ideal (𝓞 (fixedField H)) → ℂ}
    (hv : HasLocalValues (relativeLine H χ) ψ) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (arithmeticData K).coeff (H.indClassFun χ) p n = lineCoeff ψ p n := by
  have : IsGalois (fixedField H) K := .tower_top_of_isGalois ℚ (fixedField H) K
  rw [induced_coeff_primes H (isClass_line χ) hp]
  simp_rw [residueTrace_relative]
  rw [sum_relative_line hv hp hn, ← Nat.card_congr (subgroupEquivAlgEquiv H).toEquiv]
  exact inv_mul_cancel_left₀ (by exact_mod_cast (Nat.card_pos (α := H)).ne') _

end Colmez
