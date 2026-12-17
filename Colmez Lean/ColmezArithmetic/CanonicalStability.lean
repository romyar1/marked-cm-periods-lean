import ColmezArithmetic.CanonicalEuler
import ColmezArithmetic.CanonicalRegular

/-!
# Independence of the splitting field in the height formula

Equality of the logarithmic Euler series identifies the regular
continuation on the larger field with the one on the normal closure.
This comparison does not use a period formula or a choice of periods.
-/
noncomputable section
open NumberField SharedLean.CM SharedLean.Artin New.Colmez New ArithmeticFunction
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [IsGalois ℚ L]

theorem eulerCoeff_total_inflation (ρ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    eulerCoeff ((arithmeticData L).coeff (total (splitType ι Φ))) =
      eulerCoeff ((arithmeticData K).coeff (total (splitType (ι.comp φ) Φ))) := by
  funext n
  by_cases hn : IsPrimePow n
  · obtain ⟨p, h, hp, hh, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [eulerCoeff_prime_pow _ hp hh,eulerCoeff_prime_pow _ hp hh,
      total_coeff_inflation ρ φ ι Φ ⟨p,hp⟩ h]
  simp [eulerCoeff,vonMangoldt_eq_zero_iff.mpr hn]

theorem artinZ_total_inflation [IsCMField K] (ρ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    artinZ L 0 (total (splitType ι Φ)) =
      artinZ K 0 (total (splitType (ι.comp φ) Φ)) := by
  obtain ⟨f,hf⟩ := regular_split_total (ι.comp φ) Φ
  have hg : Regular (arithmeticData L).eulerLog 0 (total (splitType ι Φ)) f := by
    refine ⟨hf.meromorphic,hf.analytic,fun z hz => ?_⟩
    rw [hf.agrees z hz]
    change -LSeries (eulerCoeff ((arithmeticData K).coeff
      (total (splitType (ι.comp φ) Φ)))) z = -LSeries (eulerCoeff ((arithmeticData L).coeff
      (total (splitType ι Φ)))) z
    rw [eulerCoeff_total_inflation ρ φ ι Φ]
  exact hg.value.trans hf.value.symm

variable [IsCMField E]

theorem canonical_artinZ (ρ : E →ₐ[ℚ] K) (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    artinZ K 0 (total (splitType ι Φ)) =
      artinZ (galoisClosureC E) 0 (total (splitType (galoisClosureC E).val Φ)) := by
  obtain ⟨f,hf⟩ := closure_factor ρ ι
  rw [artinZ_total_inflation (splitMark (ι.comp ρ)) f ι Φ,hf]

theorem artinHeightAt_eq_canonical (ρ : E →ₐ[ℚ] K) (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    artinHeightAt ι Φ = canonicalArtinHeight Φ := by
  unfold canonicalArtinHeight artinHeightAt
  rw [canonical_artinZ ρ ι Φ,canonical_conductor ρ ι Φ]

theorem artinHeightAt_eq (ρ : E →ₐ[ℚ] K) (σ : E →ₐ[ℚ] L)
    (ι : K →ₐ[ℚ] ℂ) (κ : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    artinHeightAt ι Φ = artinHeightAt κ Φ :=
  (artinHeightAt_eq_canonical ρ ι Φ).trans (artinHeightAt_eq_canonical σ κ Φ).symm

end Colmez
