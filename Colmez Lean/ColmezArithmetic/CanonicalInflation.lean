import ColmezArithmetic.Inflation
import ColmezArithmetic.CanonicalSplitting

/-!
# Inflation of the complete type and its conductor

Each mark upstairs is the composite of a unique mark downstairs with
the inclusion of the splitting fields. Reindexing by those composites
applies the marked comparisons to the entire type.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez Finset
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [IsGalois ℚ L]

theorem type_sum_inflation {W : Type} [AddCommMonoid W] [Module ℂ W]
    (ρ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L) (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E)
    (f : ((K ≃ₐ[ℚ] K) → ℂ) →ₗ[ℂ] W) (g : ((L ≃ₐ[ℚ] L) → ℂ) →ₗ[ℂ] W)
    (h : ∀ τ : E →ₐ[ℚ] K, (ι.comp φ).comp τ ∈ Φ.val →
      g (marked (splitType ι Φ) (φ.comp τ)) = f (marked (splitType (ι.comp φ) Φ) τ)) :
    g (total (splitType ι Φ)) = f (total (splitType (ι.comp φ) Φ)) := by
  symm
  rw [total,total,map_sum,map_sum]
  refine sum_bij (fun τ _ => φ.comp τ)
    (fun _ hτ => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hτ).2⟩) ?_ ?_ ?_
  · intro τ _ σ _ he
    exact AlgHom.ext fun x => φ.injective (AlgHom.congr_fun he x)
  · intro σ hσ
    obtain ⟨a,rfl⟩ := exists_transport (φ.comp ρ) σ
    rw [← comp_restrict_label] at hσ
    exact ⟨restrictAlong φ a • ρ,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hσ).2⟩,comp_restrict_label _ _ _⟩
  · intro τ hτ
    exact (h τ (mem_filter.mp hτ).2).symm

theorem total_inflation (ρ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    (total (splitType ι Φ) : (L ≃ₐ[ℚ] L) → ℂ) =
      pullAlong φ (total (splitType (ι.comp φ) Φ)) :=
  type_sum_inflation ρ φ ι Φ (pullAlong φ) LinearMap.id
    (fun τ _ => marked_inflation φ ι Φ τ)

theorem conductor_total_inflation (ρ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    conductor L (total (splitType ι Φ)) = conductor K (total (splitType (ι.comp φ) Φ)) :=
  type_sum_inflation ρ φ ι Φ (conductor K) (conductor L) (conductor_inflation φ ι Φ)

theorem period_total_inflation (P : AbsolutePeriod) (ρ : E →ₐ[ℚ] K)
    (φ : K →ₐ[ℚ] L) (ι : L →ₐ[ℚ] Qbar) (ω : Qbar →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    periodOn P ι (total (splitType (ω.comp ι) Φ)) =
      periodOn P (ι.comp φ) (total (splitType (ω.comp (ι.comp φ)) Φ)) := by
  rw [total_inflation ρ φ,periodOn_comp]
  rfl

end Colmez
