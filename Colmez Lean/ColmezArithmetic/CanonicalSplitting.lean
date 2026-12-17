import Colmez.AbsolutePeriod
import SharedLean.CM.Galois
import Lib.General.NumberTheory.TotallyRealBase

/-!
# The canonical CM splitting field in the complex numbers

The normal closure contains the images of all complex embeddings of the
given field. An embedding into the fixed algebraic closure is chosen so
that the prescribed embedding of that closure recovers the inclusion.
Every other normal splitting field receives a compatible map from it.
-/
noncomputable section
open NumberField New SharedLean.CM
namespace Colmez

section
variable (E : Type) [Field E] [NumberField E] (ω : Qbar →ₐ[ℚ] ℂ)

theorem exists_splittingMap :
    ∃ j : galoisClosureC E →ₐ[ℚ] Qbar, ω.comp j = (galoisClosureC E).val := by
  let i : galoisClosureC E →ₐ[ℚ] Qbar := IsAlgClosed.lift
  obtain ⟨g,hg⟩ := (embeddingEquiv (galoisClosureC E) (ω.comp i)).surjective
    (galoisClosureC E).val
  exact ⟨i.comp g.toAlgHom,hg⟩

def splittingMap : galoisClosureC E →ₐ[ℚ] Qbar := (exists_splittingMap E ω).choose

theorem splittingMap_spec : ω.comp (splittingMap E ω) = (galoisClosureC E).val :=
  (exists_splittingMap E ω).choose_spec

end

variable {E : Type} [Field E] [NumberField E]

def splitMark (η : E →ₐ[ℚ] ℂ) : E →ₐ[ℚ] galoisClosureC E := toGaloisClosureC E η.toRingHom

theorem splitMark_spec (ω : Qbar →ₐ[ℚ] ℂ) (η : E →ₐ[ℚ] ℂ) :
    (ω.comp (splittingMap E ω)).comp (splitMark η) = η := by
  rw [splittingMap_spec]
  rfl

theorem exists_cm_splitting [IsCMField E] (ω : Qbar →ₐ[ℚ] ℂ) (η : E →ₐ[ℚ] ℂ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (_ : IsCMField K)
      (j : K →ₐ[ℚ] Qbar) (ρ : E →ₐ[ℚ] K), (ω.comp j).comp ρ = η :=
  ⟨galoisClosureC E,inferInstance,inferInstance,inferInstance,inferInstance,
    splittingMap E ω,splitMark η,splitMark_spec ω η⟩

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem closure_le_range (ρ : E →ₐ[ℚ] K) (ι : K →ₐ[ℚ] ℂ) :
    galoisClosureC E ≤ ι.fieldRange := by
  refine (galoisClosureC_le_of_algHom ρ).trans ?_
  rw [galoisClosureC_eq_iSup_fieldRange K]
  refine iSup_le fun σ _ ⟨x,hx⟩ => ?_
  obtain ⟨g,hg⟩ := (embeddingEquiv K ι).surjective σ.toRatAlgHom
  exact ⟨g x,(AlgHom.congr_fun hg x).trans hx⟩

theorem closure_factor (ρ : E →ₐ[ℚ] K) (ι : K →ₐ[ℚ] ℂ) :
    ∃ f : galoisClosureC E →ₐ[ℚ] K, ι.comp f = (galoisClosureC E).val := by
  let j := AlgEquiv.ofInjectiveField ι
  let f := j.symm.toAlgHom.comp (IntermediateField.inclusion (closure_le_range ρ ι))
  exact ⟨f, AlgHom.ext fun x => congrArg Subtype.val (j.apply_symm_apply
    (IntermediateField.inclusion (closure_le_range ρ ι) x))⟩

theorem splittingMap_factor (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar) (ρ : E →ₐ[ℚ] K) :
    ∃ f : galoisClosureC E →ₐ[ℚ] K, j.comp f = splittingMap E ω := by
  obtain ⟨f,hf⟩ := closure_factor ρ (ω.comp j)
  exact ⟨f,AlgHom.ext fun x => ω.injective
    ((AlgHom.congr_fun hf x).trans (AlgHom.congr_fun (splittingMap_spec E ω) x).symm)⟩

end Colmez
