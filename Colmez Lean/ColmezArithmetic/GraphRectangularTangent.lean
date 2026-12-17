import Lib.CM.Colmez.TangentTransport
import ColmezArithmetic.GraphFibre
import ColmezArithmetic.GraphPullback

/-!
# Tangent transport and the homomorphism on each complex fibre

The two Lie charts may have different dimensions. Taking the common
action ring to be the integers also permits different CM fields.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField
namespace New.Arakelov
variable {K : Type} [Field K] [NumberField K]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
    {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    {V : A.left.Opens} {z : ι → Γ(A.left,V)} {V' : B.left.Opens} {z' : ι' → Γ(B.left,V')}
    {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}

theorem IsTangentTransport.of_rectangular_hom (f : A ⟶ B) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m') :
    IsTangentTransport z z' (fun σ => compHom f (T := Over.mk (complexBase σ)))
      (tangentMapₗ f z' hz hz' (genDualBase_eq K)) where
  holomorphic _ _ _ _ he := he.comp_hom f.left
  chain σ _ _ e he w := fderiv_chart_comp_hom_eq_mulVec (O := O) f hz hz' σ e he w
  lie := map_tangentMap_lieLattice_le f hz hz'

end New.Arakelov

open New New.Arakelov New.Variety
namespace Colmez.Graph
open Vacuum.Refinement
variable {L : Type} [Field L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    (σ : L →+* ℂ) (f : A ⟶ B)

abbrev fibreHom : fibre σ A ⟶ fibre σ B :=
  (Over.pullback (complexBase σ)).map f

theorem fibreHom_additive [IsAdditive f] : IsAdditive (fibreHom σ f) :=
  pull_additive _ f

omit [IsAbelianScheme A] [IsAbelianScheme B] in
theorem fibreHom_square :
    (fibreHom σ f).left ≫ (projection σ B).left = (projection σ A).left ≫ f.left :=
  pull_fst _ f

theorem point_fibreHom (x : ComplexPoint (fibre σ A)) :
    pointMap (x ≫ fibreHom σ f) = pointMap x ≫ f := by
  apply Over.OverMorphism.ext
  rw [pointMap_left,Over.comp_left,Category.assoc,fibreHom_square,
    Over.comp_left,pointMap_left,Category.assoc]

end Colmez.Graph
