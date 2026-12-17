import ColmezArithmetic.RectVanishing

/-!
# Marked equality at any splitting embedding and stable height for every type

The degree identity is independent of the chosen embedding of the
absolute algebraic closure. For the stable height of an arbitrary CM
type only the mean on its own normal closure is needed.
-/

noncomputable section
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ComponentPositive
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {ω : Qbar →ₐ[ℚ] ℂ} (h : ComponentPositive ω) (models : CompatibleModels)
include h models

theorem error_zero (hm : MeanFormula K) {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}
    (A : CMModel η S) (hA : A.Compatible) (i : Fin A.n) : A.componentError i = 0 := by
  let j : K →ₐ[ℚ] Qbar := IsAlgClosed.lift
  obtain ⟨g,hg⟩ := (embeddingEquiv K (ω.comp j)).surjective η
  have he : ω.comp (j.comp g.toAlgHom) = η := hg
  subst η
  exact h.zero_of_mean (j.comp g.toAlgHom) models hm A hA i

theorem height_of_closure (hm : MeanFormula (New.galoisClosureC E)) (S : EmbeddingType E) :
    (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S :=
  h.height_of_mean (splittingMap E ω) models hm (splitMark (IsAlgClosed.lift : E →ₐ[ℚ] ℂ)) S

theorem height_of_means
    (mean : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsCMField F], MeanFormula F)
    (S : EmbeddingType E) : (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S :=
  h.height_of_closure models (mean _) S

end Colmez.ComponentPositive
