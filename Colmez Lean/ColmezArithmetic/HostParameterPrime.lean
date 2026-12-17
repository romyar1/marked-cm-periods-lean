/-
Adapted from Axiom Math, New/Reduction/Zeros/Criterion.lean, lines 1740–1782,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import New.Reduction.Zeros.Criterion

/-!
# Arbitrarily large totally positive prime generators in a prescribed ray

The density theorem is stated for a complex-valued weight on the
degree-one primes. If every acceptable generator had bounded norm,
that weight would vanish outside a finite set, contradicting density one.
-/

noncomputable section
namespace Colmez.HostParameter

open NumberField New Filter
open scoped Classical

variable (k : Type) [Field k] [NumberField k] [IsTotallyReal k]

theorem prime_generator (q B : ℕ) [NeZero q]
    {δ₀ : 𝓞 k} (hδ₀_ne : δ₀ ≠ 0) (hδ₀_cop : IsCoprime δ₀ (q : 𝓞 k)) :
    ∃ δ : 𝓞 k, (∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) ∧
      (Ideal.span {δ}).absNorm.Prime ∧ B < (Ideal.span {δ}).absNorm ∧
      (q : 𝓞 k) ∣ δ - δ₀ := by
  obtain ⟨_,_,hd⟩ := New.hasPrimeDensity_totallyPositive_prime_modEq k q hδ₀_ne hδ₀_cop
  have good : ∃ v : New.FinPlace k, v.q.Prime ∧ B < v.q ∧
      ∃ δ : 𝓞 k, (∀ σ : k →+* ℝ, 0 < σ (δ : k)) ∧ Ideal.span {δ} = v.asIdeal ∧
        (q : 𝓞 k) ∣ δ - δ₀ := by
    by_contra h
    have bad : (1 : ℂ).re ≤ (0 : ℂ).re := by
      apply hd.re_le_re (New.hasPrimeDensity_const (K := k) 0)
      filter_upwards [(Northcott.finite_le (h := New.FinPlace.q (E := k)) B).compl_mem_cofinite]
        with v hv hp
      have hn : ¬(¬(v.q : ℤ) ∣ NumberField.discr k ∧
          ∃ δ : 𝓞 k, (∀ σ : k →+* ℝ, 0 < σ (δ : k)) ∧ Ideal.span {δ} = v.asIdeal ∧
            (q : 𝓞 k) ∣ δ - δ₀) :=
        fun he => h ⟨v,hp,lt_of_not_ge hv,he.2⟩
      simp [hn]
    norm_num at bad
  obtain ⟨v,hp,hB,δ,hδ,hs,hc⟩ := good
  refine ⟨δ,?_,by rw [hs]; exact hp,by rw [hs]; exact hB,hc⟩
  intro ψ
  have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal ψ
  let σ : k →+* ℝ :=
    { toFun := fun x ↦ (ψ x).re
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx := Complex.conj_eq_iff_im.1 (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) x)
        have hy := Complex.conj_eq_iff_im.1 (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) y)
        simp [hx, hy]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  exact hδ σ

end Colmez.HostParameter
