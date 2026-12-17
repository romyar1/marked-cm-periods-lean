import ColmezArithmetic.RectErrors
import ColmezArithmetic.HostMarks
import ColmezArithmetic.SymbolTheorem

/-!
# Period comparison restricted to compatible models

Only period pairs transported from one distinguished embedding are used.
For such models, the normalized logarithm gives the actual marked error.
The sum of these errors measures the difference of the two heights.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real ComplexOrder
namespace Colmez

def CompatibleRatios (ω : Qbar →ₐ[ℚ] ℂ) (P : AbsolutePeriod) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {E : Type} [Field E] [NumberField E]
    [IsCMField E] (j : K →ₐ[ℚ] Qbar) {T : EmbeddingType E} (B : CMModel (ω.comp j) T),
    B.Compatible → ∀ b : B.Betti, b.IsRational → ∀ i : Fin B.n,
      ∃ x y, b.Symbol (periodOn P j) i x y ∧ b.OppositeSymbol i x y (periodOn P j)

namespace CompatibleRatios
variable {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod} (h : CompatibleRatios ω P)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {E : Type} [Field E]
    [NumberField E] [IsCMField E] {j : K →ₐ[ℚ] Qbar} {T : EmbeddingType E}
    (B : CMModel (ω.comp j) T) (he : B.Compatible)
include h he

theorem symbols : B.Symbols (periodOn P j) := by
  obtain ⟨b,hb⟩ := B.exists_rational_betti he.1
  intro i
  obtain ⟨x,y,hs,_⟩ := h j B he b hb i
  exact ⟨b,x,y,hs⟩

theorem normalized : P 1 = (Real.log (2 * π) : ℂ) := by
  obtain ⟨b,hb⟩ := B.exists_rational_betti he.1
  have hn : 0 < B.n := by
    have := finrank_pos (R := ℚ) (M := E)
    rw [← B.size] at this
    omega
  obtain ⟨x,y,hs,ho⟩ := h j B he b hb ⟨0,hn⟩
  exact b.normalize _ _ _ hs ho

theorem component_error (i : Fin B.n) :
    B.componentError i =
      discrepancy (periodOn P j) (artinZ K 0) (marked (splitType (ω.comp j) T) (B.τ i)) := by
  have hc := B.component_of_symbol (h.symbols B he i)
  unfold ComponentIdentity at hc
  simp only [CMModel.componentError,CMModel.contribution,discrepancy,LinearMap.sub_apply,
    LinearMap.comp_apply]
  linear_combination hc / 2


theorem height_error (ρ : E →ₐ[ℚ] K) :
    discrepancy (periodOn P j) (artinZ K 0) (total (splitType (ω.comp j) T)) =
      (stableFaltingsHeight T : ℂ) - canonicalArtinHeight T := by
  rw [← he.sum_error ρ,total_enum B.distinct B.covers,map_sum]
  exact Finset.sum_congr rfl fun i _ => (h.component_error B he i).symm

omit he in
theorem mark_nonnegative [IsCMField K] (models : CompatibleModels) (pos : ComponentPositive ω)
    (j : K →ₐ[ℚ] Qbar) (S : EmbeddingType E) (τ : E →ₐ[ℚ] K)
    (ht : τ ∈ splitType (ω.comp j) S) :
    0 ≤ discrepancy (periodOn P j) (artinZ K 0) (marked (splitType (ω.comp j) S) τ) := by
  obtain ⟨A,_,ha⟩ := models E K (ω.comp j) S τ
  rw [← A.covers] at ht
  obtain ⟨i,rfl⟩ := ht
  obtain ⟨x,hx,hval⟩ := pos j A ha i
  rw [← h.component_error A ha i,hval]
  exact Complex.zero_le_real.mpr hx

omit he in
theorem total_error (models : CompatibleModels) (j : K →ₐ[ℚ] Qbar) (ρ : E →ₐ[ℚ] K)
    (S : EmbeddingType E) :
    discrepancy (periodOn P j) (artinZ K 0) (total (splitType (ω.comp j) S)) =
      (stableFaltingsHeight S : ℂ) - canonicalArtinHeight S := by
  obtain ⟨A,_,ha⟩ := models E K (ω.comp j) S ρ
  exact h.height_error A ha ρ

omit he in
theorem sum_zero (models : CompatibleModels) (j : K →ₐ[ℚ] Qbar) (ρ : E →ₐ[ℚ] K)
    (avg : SumHeightFormula E) :
    ∑ S : EmbeddingType E, discrepancy (periodOn P j) (artinZ K 0)
      (total (splitType (ω.comp j) S)) = 0 := by
  simp_rw [h.total_error models j ρ]
  exact (Finset.sum_sub_distrib ..).trans (sub_eq_zero.mpr avg)

end CompatibleRatios
end Colmez
