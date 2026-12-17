import Lib.CM.Colmez.HodgeDualIsogeny

/-! The normalized index calculation in Lemma 2.2 in Axiom Math's
diagonal period charts. The hypotheses identify the content ideal
of the tangent map and its absolute Hodge pairing at each embedding.
The norm of the coefficient is deduced, not assumed. -/

noncomputable section
open New.Arakelov NumberField Module
open scoped Real
namespace Colmez

variable {E K : Type} [Field E] [Field K] [NumberField E] [NumberField K] [Algebra E K]

/-- After principalizing the polarization ideal, its generator has the
required average logarithm, independently of the principalizing field. -/
theorem content_log (a : Ideal (𝓞 E)) (u : 𝓞 K) (hu : u ≠ 0) (q : ℕ)
    (ha : a.absNorm = q ^ 2)
    (he : Ideal.span {u} = a.map (algebraMap (𝓞 E) (𝓞 K))) :
    (∑ σ : K →+* ℂ, Real.log ‖σ u‖) / finrank ℚ K =
      2 * Real.log q / finrank ℚ E := by
  have hnu : (u : K) ≠ 0 := by exact_mod_cast hu
  have hn : |(Algebra.norm ℚ (u : K) : ℝ)| =
      ((Ideal.span {u}).absNorm : ℝ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Rat.cast_intCast,
      Nat.cast_natAbs, Int.cast_abs]
  rw [sum_log_norm_embeddings _ hnu, hn, he, Ideal.absNorm_algebraMap, ha,
    ← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 K) K, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, ← finrank_mul_finrank ℚ E K, Nat.cast_mul]
  have h₁ : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have h₂ : (0 : ℝ) < finrank E K := by exact_mod_cast finrank_pos
  norm_num
  field_simp

/-- Lemma 2.2 conditional on the geometric descriptions of the differential
of the polarization and of the dual Hodge pairing. Here `h σ` denotes
the diagonal value of the Appell–Humbert form at the primitive vector. -/
theorem tangent_length {ι : Type} (t t' : (K →+* ℂ) → ι → ℂ) (i : ι)
    (ht : ∀ σ, t σ i ≠ 0) (ht' : ∀ σ, t' σ i ≠ 0)
    (a : Ideal (𝓞 E)) (u : 𝓞 K) (hu : u ≠ 0) (q : ℕ)
    (ha : a.absNorm = q ^ 2)
    (he : Ideal.span {u} = a.map (algebraMap (𝓞 E) (𝓞 K)))
    (h : (K →+* ℂ) → ℝ)
    (hpair : ∀ σ, π * h σ = ‖t σ i‖ * ‖t' σ i‖ * ‖σ u‖) :
    (∑ σ, Real.log (π * h σ)) / finrank ℚ K =
      2 * hodgeMarkedHeight K t t' i + 2 * Real.log q / finrank ℚ E := by
  have hnu : (u : K) ≠ 0 := by exact_mod_cast hu
  have hlog (σ : K →+* ℂ) : Real.log (π * h σ) =
      (Real.log ‖t σ i‖ + Real.log ‖t' σ i‖) + Real.log ‖σ u‖ := by
    rw [hpair, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr (ht σ))
      (norm_ne_zero_iff.mpr (ht' σ))) (norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hnu)),
      Real.log_mul (norm_ne_zero_iff.mpr (ht σ)) (norm_ne_zero_iff.mpr (ht' σ))]
  simp only [hlog, Finset.sum_add_distrib, hodgeMarkedHeight]
  rw [add_div, content_log a u hu q ha he]
  ring

end Colmez
