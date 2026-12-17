import ColmezArithmetic.SplitPeriods

/-!
# Enumerating the marked and conjugate embeddings

One embedding of E into the normal field K ensures that all conjugates
split there. The two parts of the CM type have equal size. We use the
resulting finite enumeration for geometric charts over extensions of K.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E)

theorem dualLabel_involution : Function.Involutive (dualLabel (E := E) (K := K)) := by
  intro τ
  ext x
  exact congrArg τ (IsCMField.complexConj_apply_apply E x)

def complementEquiv : splitType η Φ ≃ ↥(splitType η Φ)ᶜ where
  toFun τ := ⟨dualLabel τ.val,(dualLabel_mem η Φ τ.val).mpr τ.prop⟩
  invFun τ := ⟨dualLabel τ.val,(dualLabel_mem η Φ _).mp (by
    rw [dualLabel_involution τ.val]; exact τ.prop)⟩
  left_inv τ := Subtype.ext (dualLabel_involution τ.val)
  right_inv τ := Subtype.ext (dualLabel_involution τ.val)

abbrev typeDimension := Fintype.card (splitType η Φ)

def typeLabel (i : Fin (typeDimension η Φ)) : E →ₐ[ℚ] K :=
  ((Fintype.equivFin (splitType η Φ)).symm i).val

omit [IsCMField E] in
theorem typeLabel_injective : Function.Injective (typeLabel η Φ) :=
  Subtype.val_injective.comp (Fintype.equivFin (splitType η Φ)).symm.injective

omit [IsCMField E] in
theorem typeLabel_range : Set.range (typeLabel η Φ) = splitType η Φ := by
  ext τ
  constructor
  · rintro ⟨i,rfl⟩
    exact ((Fintype.equivFin (splitType η Φ)).symm i).prop
  · intro h
    exact ⟨Fintype.equivFin _ ⟨τ,h⟩,by simp [typeLabel]⟩

theorem typeDimension_eq [IsGalois ℚ K] (ρ : E →ₐ[ℚ] K) :
    2 * typeDimension η Φ = finrank ℚ E := by
  have H : Fintype.card (E →ₐ[ℚ] K) = finrank ℚ E := by
    apply AlgHom.card_of_splits
    intro x
    rw [← minpoly.algHom_eq ρ ρ.injective x]
    exact Normal.splits (inferInstance : Normal ℚ K) (ρ x)
  have hc := Fintype.card_congr (complementEquiv η Φ)
  rw [Fintype.card_compl_set] at hc
  unfold typeDimension
  omega

end Colmez
