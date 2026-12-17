import ColmezArithmetic.IntrinsicComponent
import ColmezArithmetic.DirectSign

/-!
# The marked lower bound with no model among the parameters

The marked function is evaluated in the normal closure of the original
CM field. Both the analytic expression and the component degree use
the original embedding of that field into the complex numbers.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    {η : K →ₐ[ℚ] ℂ} {ξ : L →ₐ[ℚ] ℂ} {S : EmbeddingType E}

theorem componentHeight_spec {τ : E →ₐ[ℚ] ℂ} (ht : τ ∈ S.val) :
    HasComponentHeight S τ (componentHeight S τ) := by
  obtain ⟨_,A,i,ha,hi,rfl⟩ := has_component_height ht
  refine ⟨A,i,ha,hi,?_⟩
  have e : (galoisClosureC E).val.comp (A.τ i) = τ := by rw [hi]; rfl
  exact (congrArg (componentHeight S) e).symm.trans (componentHeight_eq A ha i)

theorem sign_at_model [IsCMField K] (A : CMModel η S) (ha : A.Compatible) (i : Fin A.n) :
    threshold (artinZ K 1) (marked (splitType η S) (A.τ i)) (rootDiscr E) ≤
      2 * (A.C.part A.D i : ℂ) := by
  let ω : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨j,rfl⟩ : ∃ j : K →ₐ[ℚ] Qbar, ω.comp j = η :=
    ⟨(splittingMap K ω).comp (splitMark η),splitMark_spec ω η⟩
  exact marked_bound A ha i

/-- Theorem thm:sign. No mean height or period comparison is assumed. -/
theorem marked_height_lower_bound (S : EmbeddingType E) (τ : E →ₐ[ℚ] ℂ) (ht : τ ∈ S.val) :
    (Real.log (rootDiscr E / (2 * π)) : ℂ) - Real.eulerMascheroniConstant +
      artinZ (galoisClosureC E) 1
        (oddPart (marked (splitType (galoisClosureC E).val S) (splitMark τ))) ≤
      2 * (componentHeight S τ : ℂ) := by
  obtain ⟨A,i,ha,hi,he⟩ := componentHeight_spec ht
  have h := sign_at_model A ha i
  rw [hi] at h
  rw [he]
  exact h

end Colmez
