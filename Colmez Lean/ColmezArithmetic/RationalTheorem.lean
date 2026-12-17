import ColmezArithmetic.RationalTypes

/-!
# The Colmez conjecture on CM⁰

The sole input is the cited averaged height theorem on normal CM
fields. The normalized rational-linear functional on CM⁰ is unique.
Every complex-linear extension gives the same value on all the
class functions in the statement. The height statement applies
to all CM fields, including nonnormal fields.
-/
noncomputable section
open SharedLean.CM SharedLean.ScalarRelations NumberField
open scoped Classical
namespace Colmez
variable {ω : Qbar →ₐ[ℚ] ℂ} {h : RationalHeight} {P : AbsolutePeriod}

theorem IsColmezHeight.formula (hh : IsColmezHeight ω h) (he : ComplexExtension h P)
    {K : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K] (j : K →ₐ[ℚ] Qbar)
    (avg : YuanZhang K) {u : (K ≃ₐ[ℚ] K) → ℂ}
    (hc : IsClass u) (hb : (conjugation K).Balanced u) :
    periodOn P j u = artinZ K 0 (dual u) :=
  (colmez_period_theorem (ω.comp j) avg).2 _ ((he.colmez_iff.mpr hh) j) u hc hb

theorem IsColmezHeight.height (hh : IsColmezHeight ω h)
    {K E : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [IsCMField E] (S : EmbeddingType E)
    (j : K →ₐ[ℚ] Qbar) (ρ : E →ₐ[ℚ] K) (avg : YuanZhang K) :
    (stableFaltingsHeight S : ℂ) = -artinZ K 0 (total (splitType (ω.comp j) S)) -
      conductor K (total (splitType (ω.comp j) S)) / 2 := by
  obtain ⟨P,hP⟩ := exists_complexExtension h
  have he := hh.formula hP j avg (total_class _) (split_total_balanced (ω.comp j) S)
  rw [dual_total] at he
  rw [IsColmezHeight.faltings j S hh ρ,← hP,typeClass_cast,← he]
  rfl

theorem colmez_conjecture
    (avg : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K], YuanZhang K) :
    (∃! ht : RationalHeight, ∀ ω : Qbar →ₐ[ℚ] ℂ, IsColmezHeight ω ht) ∧
    (∀ (ω : Qbar →ₐ[ℚ] ℂ) (ht : RationalHeight), IsColmezHeight ω ht →
      (∃ P, ComplexExtension ht P) ∧
        ∀ (P : AbsolutePeriod), ComplexExtension ht P →
          ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
            (j : K →ₐ[ℚ] Qbar) (u : (K ≃ₐ[ℚ] K) → ℂ),
            IsClass u → (conjugation K).Balanced u → periodOn P j u = artinZ K 0 (dual u)) ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (S : EmbeddingType E),
      (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S := by
  obtain ⟨⟨P,hP⟩,_,hh⟩ := colmez_theorem avg
  refine ⟨⟨realPart P,fun ω => ColmezPeriod.real (hP ω),?_⟩,?_,hh⟩
  · intro k hk
    let ξ : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
    exact (hk ξ).unique (ColmezPeriod.real (hP ξ))
  · intro ω ht hht
    refine ⟨exists_complexExtension ht,?_⟩
    intro Q he K _ _ _ _ j u hc hb
    exact hht.formula he j (avg K) hc hb

end Colmez
