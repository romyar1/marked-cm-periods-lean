import ColmezArithmetic.CanonicalAnalytic

/-!
# Geometric CM heights with no chosen projective embedding

The action of the integers of the CM field on a smooth abelian scheme
is specified at one complex fibre by the set of its distinct Lie
characters. The base field of the scheme need not split the CM field.
-/
noncomputable section
open New New.Arakelov NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
namespace Colmez
variable {E : Type} [Field E] [NumberField E] {Φ : EmbeddingType E} {h : ℝ}

/-- The height of an abelian scheme of CM type Φ. The scheme is defined
over an arbitrary number ring and has the indicated complex Lie type
at one embedding of its field of definition. -/
def GeometricHeight (Φ : EmbeddingType E) (h : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : L →+* ℂ) (n : ℕ)
    (e : Fin n → E →ₐ[ℚ] ℂ) (A : Over (Spec (of (𝓞 L))))
    (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A),
    Function.Injective e ∧ Set.range e = Φ.val ∧ SmoothOfRelativeDimension n A.hom ∧
    ComplexLieType A σ e ∧ h = faltingsHeight A

theorem AnalyticHeight.geometric (ha : AnalyticHeight Φ h) : GeometricHeight Φ h := by
  obtain ⟨L,hL,hN,σ,n,e,A,hA,act,hi,hr,sm,hu,_,hh⟩ := ha
  exact ⟨L,hL,hN,σ,n,e,A,hA,act,hi,hr,sm,hu,hh⟩

end Colmez
