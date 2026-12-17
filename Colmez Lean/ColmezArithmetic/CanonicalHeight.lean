import ColmezArithmetic.CanonicalInflation
import ColmezArithmetic.ArtinTheory
import SharedLean.CM.Overlap

/-!
# A height expression attached to the CM type alone

We use the normal closure inside the complex numbers. The conductor
and the absolute period of the complete type agree over every splitting
field. The two period formulas therefore suffice to compare the
logarithmic derivatives at zero as well.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez New
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]

def artinHeightAt (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) : ℂ :=
  -artinZ K 0 (total (splitType ι Φ)) - conductor K (total (splitType ι Φ)) / 2

def canonicalArtinHeight (Φ : EmbeddingType E) : ℂ :=
  artinHeightAt (galoisClosureC E).val Φ

theorem canonicalArtinHeight_spec (ω : Qbar →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    canonicalArtinHeight Φ =
      -artinZ (galoisClosureC E) 0 (total (splitType (ω.comp (splittingMap E ω)) Φ)) -
        conductor (galoisClosureC E) (total (splitType (ω.comp (splittingMap E ω)) Φ)) / 2 := by
  rw [splittingMap_spec]
  rfl

theorem canonical_conductor (ρ : E →ₐ[ℚ] K) (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    conductor K (total (splitType ι Φ)) =
      conductor (galoisClosureC E) (total (splitType (galoisClosureC E).val Φ)) := by
  obtain ⟨f,hf⟩ := closure_factor ρ ι
  rw [conductor_total_inflation (splitMark (ι.comp ρ)) f ι, hf]

theorem canonical_period (P : AbsolutePeriod) (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (ρ : E →ₐ[ℚ] K) (Φ : EmbeddingType E) :
    periodOn P j (total (splitType (ω.comp j) Φ)) =
      periodOn P (splittingMap E ω) (total (splitType (galoisClosureC E).val Φ)) := by
  obtain ⟨f,hf⟩ := splittingMap_factor ω j ρ
  rw [period_total_inflation P (splitMark ((ω.comp j).comp ρ)) f j ω, hf, splittingMap_spec]

omit [IsGalois ℚ K] in
theorem split_total_balanced [IsCMField K] (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    (conjugation K).Balanced (total (splitType ι Φ)) := by
  apply total_balanced
  intro τ
  have he : ι.comp ((conjugation K).val • τ) = bar E (ι.comp τ) :=
    AlgHom.ext fun x => IsCMField.complexEmbedding_complexConj K ι.toRingHom (τ x)
  change ι.comp ((conjugation K).val • τ) ∈ Φ.val ↔ ι.comp τ ∉ Φ.val
  rw [he, Φ.property]

theorem artinHeightAt_of_period [IsCMField E] [IsCMField K]
    (P : AbsolutePeriod) (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar) (ρ : E →ₐ[ℚ] K)
    (Φ : EmbeddingType E)
    (h : PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0))
    (hcanon : PeriodFormula (conjugation (galoisClosureC E))
      (periodOn P (splittingMap E ω)) (artinZ (galoisClosureC E) 0)) :
    artinHeightAt (ω.comp j) Φ = canonicalArtinHeight Φ := by
  have h₁ := h _ (total_class _) (split_total_balanced (ω.comp j) Φ)
  have h₀ := hcanon _ (total_class _) (split_total_balanced (galoisClosureC E).val Φ)
  rw [dual_total] at h₁ h₀
  unfold canonicalArtinHeight artinHeightAt
  rw [← h₁, ← h₀, canonical_period P ω j ρ Φ, canonical_conductor ρ]

end Colmez
