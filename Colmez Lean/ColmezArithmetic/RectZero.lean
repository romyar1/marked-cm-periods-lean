import ColmezArithmetic.RectErrors
import ColmezArithmetic.SumHeight

/-!
# Vanishing at every mark from equality of the sum over types

All components are nonnegative. Their sum for one type is intrinsic and
hence independent of the compatible model. We first sum over the types,
then return to the specified model to isolate a particular mark.
-/
noncomputable section
open NumberField SharedLean.CM Finset
open scoped Classical ComplexOrder
namespace Colmez.ComponentPositive
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {ω : Qbar →ₐ[ℚ] ℂ} (h : ComponentPositive ω)
    (j : K →ₐ[ℚ] Qbar) {S : EmbeddingType E}
    (A : CMModel (ω.comp j) S) (hA : A.Compatible)
include h

include hA in
theorem nonneg (i : Fin A.n) : 0 ≤ A.componentError i := by
  obtain ⟨x,hx,he⟩ := h j A hA i
  rw [he,Complex.nonneg_iff]
  exact ⟨hx,rfl⟩

include j in
theorem height_nonneg (models : CompatibleModels) (ρ : E →ₐ[ℚ] K) (T : EmbeddingType E) :
    0 ≤ (stableFaltingsHeight T : ℂ) - canonicalArtinHeight T := by
  obtain ⟨B,_,hb⟩ := models E K (ω.comp j) T ρ
  rw [← hb.sum_error ρ]
  exact sum_nonneg fun i _ => h.nonneg j B hb i

include j in
theorem height_of_sum (models : CompatibleModels) (ρ : E →ₐ[ℚ] K)
    (hs : SumHeightFormula E) (T : EmbeddingType E) :
    (stableFaltingsHeight T : ℂ) = canonicalArtinHeight T := by
  have h0 : ∑ T : EmbeddingType E, ((stableFaltingsHeight T : ℂ) - canonicalArtinHeight T) = 0 :=
    by rw [sum_sub_distrib,sub_eq_zero]; exact hs
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun S _ => h.height_nonneg j models ρ S)).mp h0 T (mem_univ T))

include hA in
theorem zero_of_sum (models : CompatibleModels) (ρ : E →ₐ[ℚ] K)
    (hs : SumHeightFormula E) (i : Fin A.n) : A.componentError i = 0 := by
  have h0 := hA.sum_error ρ
  rw [h.height_of_sum j models ρ hs,sub_self] at h0
  exact (sum_eq_zero_iff_of_nonneg (fun k _ => h.nonneg j A hA k)).mp h0 i (mem_univ i)

end Colmez.ComponentPositive
