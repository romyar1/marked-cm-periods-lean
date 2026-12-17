import ColmezArithmetic.IntrinsicComponent
import ColmezArithmetic.CanonicalRatios

/-!
# Geometric marked periods without a chosen splitting field

The normalization below is evaluated on the projections of the two
integral Hodge lattices. It agrees with the logarithm computed from
any rational Betti pair on any compatible model.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    {η : K →ₐ[ℚ] ℂ} {ξ : L →ₐ[ℚ] ℂ} {S : EmbeddingType E}

def periodFromDegree (S : EmbeddingType E) (τ : E →ₐ[ℚ] ℂ) : ℂ :=
  -(componentHeight S τ : ℂ) + (Real.log (2 * π) : ℂ) / 2 +
    (Real.log (rootDiscr E) : ℂ) / 2 -
    conductor (galoisClosureC E) (marked (splitType (galoisClosureC E).val S) (splitMark τ))

omit [IsCMField E] in
theorem conductor_at_closure (τ : E →ₐ[ℚ] K) (h : η.comp τ ∈ S.val) :
    conductor (galoisClosureC E) (marked (splitType (galoisClosureC E).val S)
      (splitMark (η.comp τ))) = conductor K (marked (splitType η S) τ) := by
  obtain ⟨φ,hφ⟩ := closure_factor τ η
  have he : φ.comp (splitMark (η.comp τ)) = τ :=
    AlgHom.ext fun x => η.injective (AlgHom.congr_fun hφ (splitMark (η.comp τ) x))
  have ht : (η.comp φ).comp (splitMark (η.comp τ)) ∈ S.val := by rw [hφ]; exact h
  have hc := conductor_inflation φ η S _ ht
  rw [he,hφ] at hc
  exact hc.symm

theorem periodFromDegree_at_model (A : CMModel η S) (ha : A.Compatible) (i : Fin A.n) :
    periodFromDegree S (η.comp (A.τ i)) =
      -(A.C.part A.D i : ℂ) + (Real.log (2 * π) : ℂ) / 2 + (Real.log (rootDiscr E) : ℂ) / 2 -
        conductor K (marked (splitType η S) (A.τ i)) := by
  rw [periodFromDegree,componentHeight_eq A ha,conductor_at_closure _ (A.mark i)]

theorem periodFromDegree_eq_log (A : CMModel η S) (ha : A.Compatible) (b : A.Betti)
    (i : Fin A.n) : periodFromDegree S (η.comp (A.τ i)) = (b.markedLog i : ℂ) := by
  have ht : A.τ i ∈ splitType η S := A.mark i
  have hd := (dualLabel_mem η S _).mpr ht
  have he := congrArg Complex.ofReal (b.degree i)
  rw [periodFromDegree_at_model A ha,CMModel.Betti.markedLog]
  push_cast at he ⊢
  rw [projected_log ht,projected_log hd,full_log,axisDegree_eq,projectionDegree_eq ht,
    projectionDegree_eq hd,marked_dualLabel]
  linear_combination -he / 2

end Colmez
