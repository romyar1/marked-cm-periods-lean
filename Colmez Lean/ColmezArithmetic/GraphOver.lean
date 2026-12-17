import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import Lib.Shimura.AbelianScheme.Pairings

/-!
# Transport a homomorphism through two cartesian squares

The two pullbacks may use different models of the base changed objects.
Compatibility on points follows directly from the projections.
-/
noncomputable section
open New CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Colmez.Graph
variable {S T U : Scheme.{0}} {A B : Over S} [AddObj A] [AddObj B]
    {X Y : Over T} [AddObj X] [AddObj Y] {b : T ⟶ S}
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj Y ⟶ B}
    {D : Type} [Ring D] [ModuleObj D A] [ModuleObj D B] [ModuleObj D X] [ModuleObj D Y]

theorem transfer (hp : IsGroupBaseChange (R := D) b p)
    (hq : IsGroupBaseChange (R := D) b q) (f : A ⟶ B) [IsAdditive f] :
    ∃ g : X ⟶ Y, IsAdditive g ∧ g.left ≫ q.left = p.left ≫ f.left := by
  let g := hq.pointEquiv.symm (p ≫ f)
  have hg : (Over.map b).map g ≫ q = p ≫ f := hq.pointEquiv.apply_symm_apply _
  have point {Z : Over T} (x : Z ⟶ X) :
      hq.pointEquiv (x ≫ g) = hp.pointEquiv x ≫ f := by
    change (Over.map b).map (x ≫ g) ≫ q = ((Over.map b).map x ≫ p) ≫ f
    rw [CategoryTheory.Functor.map_comp,Category.assoc,hg,Category.assoc]
  refine ⟨g,isAdditive_of_universal ?_,congrArg Over.Hom.left hg⟩
  apply hq.pointEquiv.injective
  rw [map_add,point,point,point,map_add,AddMonObj.add_comp]

omit [AddObj A] [ModuleObj D A] in
theorem pull_ext {Z : Over U} {c : U ⟶ T}
    (u v : (Over.map c).obj Z ⟶ (Over.pullback b).obj A)
    (h : u.left ≫ pullback.fst A.hom b = v.left ≫ pullback.fst A.hom b) : u = v := by
  apply Over.OverMorphism.ext
  exact pullback.hom_ext h ((Over.w u).trans (Over.w v).symm)

end Colmez.Graph
