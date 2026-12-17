import Colmez.AbsolutePeriod
import ColmezArithmetic.ChartIndex

/-!
# Inflation in the comparison of marks

A larger Galois splitting field gives the same marked period and
conductor. The first equality follows by averaging on the quotient.
For the second, the projected ideal in the new field is the extension
of the old ideal, and we compare their normalized absolute norms.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez Finset
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem comp_restrict_label (φ : K →ₐ[ℚ] L) (τ : E →ₐ[ℚ] K) (g : L ≃ₐ[ℚ] L) :
    φ.comp ((restrictAlong φ g) • τ) = g • (φ.comp τ) :=
  AlgHom.ext fun x => restrictAlong_apply φ g (τ x)

theorem marked_inflation (φ : K →ₐ[ℚ] L) (ι : L →ₐ[ℚ] ℂ)
    (Φ : EmbeddingType E) (τ : E →ₐ[ℚ] K) :
    (marked (splitType ι Φ) (φ.comp τ) : (L ≃ₐ[ℚ] L) → ℂ) =
      pullAlong φ (marked (splitType (ι.comp φ) Φ) τ) := by
  change av _ = av (markedRaw (splitType (ι.comp φ) Φ) τ) ∘ restrictAlong φ
  rw [← av_inflate _ (restrictAlong_surjective φ)]
  apply congrArg av
  funext g
  change ind (splitType ι Φ) (g • (φ.comp τ)) =
    ind (splitType (ι.comp φ) Φ) (restrictAlong φ g • τ)
  rw [← comp_restrict_label]
  exact if_congr Iff.rfl rfl rfl

theorem period_inflation (P : AbsolutePeriod) (φ : K →ₐ[ℚ] L) (ι : L →ₐ[ℚ] Qbar)
    (ω : Qbar →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (τ : E →ₐ[ℚ] K) :
    periodOn P ι (marked (splitType (ω.comp ι) Φ) (φ.comp τ)) =
      periodOn P (ι.comp φ) (marked (splitType (ω.comp (ι.comp φ)) Φ) τ) := by
  rw [marked_inflation, periodOn_comp]
  rfl

theorem projection_extension (φ : K →ₐ[ℚ] L) (ι : L →ₐ[ℚ] ℂ)
    (Φ : EmbeddingType E) (τ : E →ₐ[ℚ] K) (hτ : (ι.comp φ).comp τ ∈ Φ.val) :
    hodgeProjection (splitType ι Φ) (φ.comp τ) 1 =
      Ideal.map (integralLabel φ) (hodgeProjection (splitType (ι.comp φ) Φ) τ 1) := by
  have h : τ ∈ splitType (ι.comp φ) Φ := hτ
  have h' : φ.comp τ ∈ splitType ι Φ := hτ
  simp only [hodgeProjection, inv_one, one_smul]
  rw [label_product _ _ (by simp [h']), label_product _ _ (by simp [h])]
  symm
  change Ideal.mapHom (integralLabel φ) _ = _
  rw [map_prod]
  refine prod_bij (fun ρ _ => φ.comp ρ) (fun _ hρ => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hρ).2⟩) ?_ ?_ ?_
  · intro ρ _ σ _ he
    exact AlgHom.ext fun x => φ.injective (AlgHom.congr_fun he x)
  · intro σ hσ
    obtain ⟨g, rfl⟩ := exists_transport (φ.comp τ) σ
    refine ⟨restrictAlong φ g • τ, mem_filter.mpr ⟨mem_univ _, ?_⟩, comp_restrict_label _ _ _⟩
    have he := (mem_filter.mp hσ).2
    rw [← comp_restrict_label] at he
    exact he
  · intro ρ _
    rw [Ideal.mapHom_apply, diffIdeal, diffIdeal, Ideal.map_span, ← Set.range_comp]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext a
    rw [Function.comp_apply, map_sub]
    rfl

theorem conductor_inflation (φ : K →ₐ[ℚ] L) (ι : L →ₐ[ℚ] ℂ)
    (Φ : EmbeddingType E) (τ : E →ₐ[ℚ] K) (hτ : (ι.comp φ).comp τ ∈ Φ.val) :
    conductor L (marked (splitType ι Φ) (φ.comp τ)) =
      conductor K (marked (splitType (ι.comp φ) Φ) τ) := by
  have h : τ ∈ splitType (ι.comp φ) Φ := hτ
  have h' : φ.comp τ ∈ splitType ι Φ := hτ
  rw [← projection_norm h', ← projection_norm h, projection_extension φ ι Φ τ hτ,
    log_norm_extended]

end Colmez
