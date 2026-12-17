import ColmezArithmetic.RectInduction
import ColmezArithmetic.RectMean
import ColmezArithmetic.RectZero

/-!
# Vanishing of all marked errors from the Galois mean

For an arbitrary CM subfield, induce its type to the chosen normal CM
splitting field. Above the given mark choose the identity embedding.
The marked functions agree on the same Galois group, and the geometric
induction formula cancels the change of root discriminant.
-/
noncomputable section
open NumberField SharedLean.CM Finset
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {ω : Qbar →ₐ[ℚ] ℂ} (j : K →ₐ[ℚ] Qbar) {S : EmbeddingType E}

namespace Rect

omit [IsCMField E] [IsGalois ℚ K] in
abbrev normalOver (η : K →ₐ[ℚ] ℂ) (τ : E →ₐ[ℚ] K) : Overfield (η.comp τ) where
  L := K
  incl := τ
  lift := η
  restriction := rfl

abbrev normalSplitting (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar) (τ : E →ₐ[ℚ] K) :
    MarkedSplitting ω j τ (normalOver (ω.comp j) τ) where
  M := K
  incl := AlgHom.id ℚ K
  ι := j
  ρ := AlgHom.id ℚ K
  compatible := rfl
  lift := rfl
  square := rfl

set_option maxHeartbeats 1700000 in
theorem error_above (A : CMModel (ω.comp j) S) (hA : A.Compatible) (i : Fin A.n)
    (B : CMModel (ω.comp j) ((normalOver (ω.comp j) (A.τ i)).induce S)) (hB : B.Compatible) :
    ∃ k : Fin B.n, B.componentError k = A.componentError i := by
  let F := normalOver (ω.comp j) (A.τ i)
  let M := normalSplitting ω j (A.τ i)
  have ht : AlgHom.id ℚ K ∈ Set.range B.τ := by
    rw [B.covers]
    exact A.mark i
  obtain ⟨k,hk⟩ := ht
  have he : (B.τ k).comp F.incl = A.τ i := by rw [hk]; rfl
  have hf := compatible_induction ω M B A hB hA he
  change 2 * B.C.part B.D k = 2 * A.C.part A.D i + Real.log (rootDiscr K / rootDiscr E) at hf
  rw [Real.log_div (rootDiscr_pos _).ne' (rootDiscr_pos _).ne'] at hf
  have hh := congrArg Complex.ofReal hf
  have hg : (marked (splitType (ω.comp j) (F.induce S)) (B.τ k) : (K ≃ₐ[ℚ] K) → ℂ) =
      marked (splitType (ω.comp j) S) (A.τ i) := by
    refine Eq.trans ?_ (congrArg (marked (splitType (ω.comp j) S)) he)
    exact marked_preimage (fun ρ : K →ₐ[ℚ] K => ρ.comp F.incl)
      (fun _ _ => rfl) (splitType (ω.comp j) S) (B.τ k)
  refine ⟨k,?_⟩
  unfold CMModel.componentError CMModel.contribution
  erw [hg]
  push_cast at hh
  rw [show rootDiscr (normalOver (ω.comp j) (A.τ i)).L = rootDiscr K from rfl]
  linear_combination hh / 2

end Rect

namespace ComponentPositive
variable (h : ComponentPositive ω) (models : CompatibleModels)
include h models

set_option maxHeartbeats 1700000 in
theorem zero_of_galois_sum (hs : SumHeightFormula K)
    (A : CMModel (ω.comp j) S) (hA : A.Compatible) (i : Fin A.n) :
    A.componentError i = 0 := by
  let T : EmbeddingType K := (Rect.normalOver (ω.comp j) (A.τ i)).induce S
  obtain ⟨B,_,hB⟩ := models K K (ω.comp j) T (AlgHom.id ℚ K)
  obtain ⟨k,hk⟩ := Rect.error_above j A hA i B hB
  exact hk.symm.trans (h.zero_of_sum j B hB models (AlgHom.id ℚ K) hs k)

theorem zero_of_mean (hm : MeanFormula K)
    (A : CMModel (ω.comp j) S) (hA : A.Compatible) (i : Fin A.n) :
    A.componentError i = 0 :=
  h.zero_of_galois_sum j models hm.sum_height A hA i

include j in
theorem height_of_mean (hm : MeanFormula K) (ρ : E →ₐ[ℚ] K) (S : EmbeddingType E) :
    (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S := by
  obtain ⟨A,_,ha⟩ := models E K (ω.comp j) S ρ
  rw [← sub_eq_zero,← ha.sum_error ρ]
  exact sum_eq_zero fun i _ => h.zero_of_mean j models hm A ha i

end ComponentPositive
end Colmez
