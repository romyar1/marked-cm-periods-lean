import ColmezArithmetic.GoodLocalDisc
import ColmezArithmetic.GoodLocalArc

/-!
# Integral extension of the exponential by the valuative criterion
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint
open MonoidalCategory ValuativeArc

variable {B : CommRingCat} {A : Over (Spec B)} [AddObj A]
    {R : Type} [CommRing R] [ValuativeArc R] {b : B ⟶ of R}

variable {V : Type} [FinComplexSpace V] {s : Spec (of ℂ) ⟶ Spec B}
    (hs : genericPt (O := R) ≫ Spec.map b = s)
    (e : V →+ (Over.mk s ⟶ A))

def fibreSource :
    (Over.map (Spec.map b)).obj (Over.mk (genericPt (O := R))) ⟶ Over.mk s :=
  Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact hs.symm)

include hs in
theorem exists_integral_exp [IsProper (extended A b).hom] :
    ∃ u : V →+ (𝟙_ (Over (Spec (of R))) ⟶ extended A b),
      ∀ z, atGeneric u z ≫ (projection A b).left = (e z).left := by
  let γ := fibreSource hs
  let G := baseChange A b
  let x (v : V) := G.pointEquiv.symm (γ ≫ e v)
  choose f hf using fun v => (bijective_restrict_genericPt (A := extended A b)).surjective (x v)
  have h₀ : f 0 = 0 := by
    apply (bijective_restrict_genericPt (A := extended A b)).injective
    rw [hf]
    simp [x]
  have hadd (x₁ x₂ : V) : f (x₁+x₂) = f x₁ + f x₂ := by
    apply (bijective_restrict_genericPt (A := extended A b)).injective
    change (toUnit _ ≫ f _) = toUnit _ ≫ (f _ + f _)
    rw [comp_add]
    have h (v : V) : toUnit (Over.mk genericPt) ≫ f v = x v := hf v
    rw [h,h,h]
    simp [x,comp_add]
  let u : V →+ (𝟙_ (Over (Spec (of R))) ⟶ extended A b) := ⟨⟨f,h₀⟩,hadd⟩
  refine ⟨u,fun z => ?_⟩
  have h : toUnit (Over.mk genericPt) ≫ u z = x z := hf z
  change (toUnit (Over.mk genericPt) ≫ u z).left ≫ _ = _
  rw [h]
  have h' := congrArg CommaMorphism.left (G.pointEquiv.apply_symm_apply (γ ≫ e z))
  change (x z).left ≫ (projection A b).left = 𝟙 _ ≫ (e z).left at h'
  exact h'.trans (Category.id_comp _)


end Colmez.Local.FrameReading
