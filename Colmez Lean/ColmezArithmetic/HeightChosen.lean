import ColmezArithmetic.HeightExistence
import ColmezArithmetic.HeightOfType
import ColmezArithmetic.CanonicalAnalytic

/-!
# Geometric realization of the height function

The number used in the average is attained for each type. Every
projective CM abelian scheme with that type has exactly this height,
also over fields which do not contain a normal closure.
-/
noncomputable section
open NumberField New SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    (good : CompletedReduction) (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
include good

theorem CompletedReduction.dual (S : EmbeddingType E) (ρ : E →ₐ[ℚ] K) :
    DualHeight (ω.comp j) S (typeHeight S) := by
  obtain ⟨h,hh⟩ := dual_height_of_reduction ω j S ρ good
  rw [hh.scheme.typeHeight_eq]
  exact hh

theorem CompletedReduction.realized (S : EmbeddingType E) (ρ : E →ₐ[ℚ] K) :
    RealizedHeight (ω.comp j) S (typeHeight S) :=
  DualHeight.realized _ _ (good.dual ω j S ρ)

theorem CompletedReduction.intrinsic (S : EmbeddingType E) : IntrinsicHeight S (typeHeight S) := by
  let ι : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact (good.dual ι (splittingMap E ι) S
    (splitMark (IsAlgClosed.lift : E →ₐ[ℚ] ℂ))).scheme.intrinsic

theorem CompletedReduction.height_iff (S : EmbeddingType E) (h : ℝ) :
    AnalyticHeight S h ↔ h = typeHeight S := by
  rw [analyticHeight_iff_intrinsic]
  exact ⟨fun hh => hh.typeHeight_eq.symm,fun he => he.symm ▸ good.intrinsic S⟩

theorem CompletedReduction.unique_height (S : EmbeddingType E) : ∃! h, AnalyticHeight S h :=
  ⟨typeHeight S,(good.height_iff S _).mpr rfl,fun h hh => (good.height_iff S h).mp hh⟩

theorem CompletedReduction.average_iff [IsCMField K] (η : K →ₐ[ℚ] ℂ) :
    GeometricAverage η ↔ MeanFormula K :=
  ⟨fun h => h typeHeight (fun S => (good.intrinsic S).scheme (AlgHom.id ℚ K) η),
    fun h => h.geometric η⟩

end Colmez
