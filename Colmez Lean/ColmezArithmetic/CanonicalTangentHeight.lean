import ColmezArithmetic.CanonicalTangentType
import ColmezArithmetic.HeightChosen

/-!
# Characterization by the algebraic tangent representation

A single complex embedding and the action on the tangent space at the
identity suffice to determine the metric height. The reduction theorem
is used only for the converse, which asserts existence of a model.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat SharedLean.CM
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {σ : L →+* ℂ} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {S : EmbeddingType E} {h : ℝ}

/-- The metric height of an abelian scheme over a number ring with the
given CM action on the tangent space at a single complex place. -/
def TangentHeight (S : EmbeddingType E) (h : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : L →+* ℂ)
    (A : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A),
    HasTangentType A σ S ∧ h = faltingsHeight A

theorem HasTangentType.geometric (ht : HasTangentType A σ S) :
    GeometricHeight S (faltingsHeight A) := by
  obtain ⟨n,e,hi,hr,sm,hu⟩ := ht.complex
  exact ⟨L,_,_,σ,n,e,A,_,_,hi,hr,sm,hu,rfl⟩

theorem tangentHeight_iff_geometric (S : EmbeddingType E) (h : ℝ) :
    TangentHeight S h ↔ GeometricHeight S h := by
  constructor
  · rintro ⟨T,hT,hN,τ,X,ha,act,ht,rfl⟩
    exact ht.geometric
  · rintro ⟨T,hT,hN,τ,n,e,X,ha,act,hi,hr,sm,hu,hh⟩
    exact ⟨T,hT,hN,τ,X,ha,act,hu.tangent hi hr sm,hh⟩

theorem tangentHeight_iff_canonical (S : EmbeddingType E) (h : ℝ) :
    TangentHeight S h ↔ SchemeHeight (galoisClosureC E).val S h :=
  (tangentHeight_iff_geometric S h).trans (geometricHeight_iff_canonical S h)

variable [IsCMField E]

theorem HasTangentType.height_eq (ht : HasTangentType A σ S) :
    faltingsHeight A = typeHeight S :=
  ((geometricHeight_iff_canonical _ _).mp ht.geometric).typeHeight_eq.symm

theorem TangentHeight.height_eq (ht : TangentHeight S h) : h = typeHeight S :=
  ((tangentHeight_iff_canonical _ _).mp ht).typeHeight_eq.symm

theorem CompletedReduction.tangent_height_iff (good : CompletedReduction)
    (S : EmbeddingType E) (h : ℝ) : TangentHeight S h ↔ h = typeHeight S :=
  (tangentHeight_iff_geometric S h).trans
    ((geometricHeight_iff_analytic S h).trans (good.height_iff S h))

end Colmez
