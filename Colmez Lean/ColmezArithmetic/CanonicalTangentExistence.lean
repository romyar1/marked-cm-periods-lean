import ColmezArithmetic.CanonicalTangentHeight
import ColmezArithmetic.SeparationWeilReduction

/-!
# The metric height is realized by the algebraic tangent type

Completed reduction supplies existence for every CM type. The
characterization of the height of an individual model used only its
integral action and its tangent representation.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat SharedLean.CM
namespace Colmez
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (S : EmbeddingType E)

theorem tangentHeight_iff (h : ℝ) : TangentHeight S h ↔ h = typeHeight S :=
  completedReduction.tangent_height_iff S h

theorem unique_tangent_height : ∃! h, TangentHeight S h :=
  ⟨typeHeight S,(tangentHeight_iff S _).mpr rfl,fun _ hh => hh.height_eq⟩

theorem exists_tangent_model :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : L →+* ℂ)
      (A : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A),
      HasTangentType A σ S ∧ faltingsHeight A = typeHeight S := by
  obtain ⟨L,hL,hN,σ,A,hA,act,ht,he⟩ := (tangentHeight_iff S _).mpr rfl
  exact ⟨L,hL,hN,σ,A,hA,act,ht,he.symm⟩

end Colmez
