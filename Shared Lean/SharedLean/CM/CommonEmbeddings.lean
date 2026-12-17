import SharedLean.CM.CommonField
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A common number field above two specified maps

The two fields need not be normal. Their embeddings in an algebraically
closed field extend the same chosen embedding of the base. The resulting
maps into a finite subfield agree exactly on that base.
-/
noncomputable section
namespace SharedLean.CM
variable {Ω K L T : Type*} [Field Ω] [CharZero Ω] [Field K] [NumberField K]
    [Field L] [NumberField L] [Field T] [NumberField T]

theorem OverFinite.contains (σ : L →ₐ[ℚ] Ω) :
    OverFinite (Ω := Ω) (fun F _ => ∃ i : L →ₐ[ℚ] F, F.val.comp i = σ) := by
  have : FiniteDimensional ℚ σ.fieldRange :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finiteDimensional
  exact ⟨σ.fieldRange,{},fun F _ h => ⟨(IntermediateField.inclusion h).comp σ.rangeRestrict,rfl⟩⟩

variable [IsAlgClosed Ω]

theorem extend_mark (η : K →ₐ[ℚ] Ω) (ψ : K →ₐ[ℚ] L) :
    ∃ σ : L →ₐ[ℚ] Ω, σ.comp ψ = η := by
  let := ψ.toAlgebra
  let := η.toAlgebra
  let σ : L →ₐ[K] Ω := IsAlgClosed.lift
  exact ⟨σ.restrictScalars ℚ,AlgHom.ext σ.commutes⟩

theorem common_embeddings (η : K →ₐ[ℚ] Ω) (ψ : K →ₐ[ℚ] L) (ξ : K →ₐ[ℚ] T) :
    ∃ (F : IntermediateField ℚ Ω) (_ : NumberField F) (i : L →ₐ[ℚ] F) (j : T →ₐ[ℚ] F),
      i.comp ψ = j.comp ξ ∧ F.val.comp (i.comp ψ) = η := by
  obtain ⟨σ,hσ⟩ := extend_mark η ψ
  obtain ⟨τ,hτ⟩ := extend_mark η ξ
  obtain ⟨F,hF,h⟩ := (OverFinite.contains σ).and (OverFinite.contains τ)
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h F le_rfl
  have ei : F.val.comp (i.comp ψ) = η := (congrArg (fun f => AlgHom.comp f ψ) hi).trans hσ
  have ej : F.val.comp (j.comp ξ) = η := (congrArg (fun f => AlgHom.comp f ξ) hj).trans hτ
  exact ⟨F,hF,i,j,AlgHom.ext fun x => F.val.injective (AlgHom.congr_fun (ei.trans ej.symm) x),ei⟩

end SharedLean.CM
