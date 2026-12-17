import Lib.Shimura.AbelianScheme.CubeSmallExt
import Lib.Shimura.AbelianScheme.Pairings

/-!
# A homomorphism as the off-diagonal entry of an automorphism

The formula works over any base scheme. It lets us apply descent for
isomorphisms to a homomorphism whose kernel may be nontrivial.
-/
noncomputable section
open New CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Colmez.Graph
variable {S : Scheme.{0}} {A B : Over S} [AddObj A] [AddObj B]
    (f : A ⟶ B)

def shear : A ⊗ B ≅ A ⊗ B where
  hom := lift (fst A B) (snd A B + (fst A B ≫ f))
  inv := lift (fst A B) (snd A B - (fst A B ≫ f))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,lift_fst,Category.id_comp]
    · rw [Category.assoc,lift_snd,AddGrpObj.comp_sub,lift_snd,← Category.assoc,lift_fst,
        add_sub_cancel_right,Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,lift_fst,Category.id_comp]
    · rw [Category.assoc,lift_snd,AddMonObj.comp_add,lift_snd,← Category.assoc,lift_fst,
        sub_add_cancel,Category.id_comp]

omit [AddObj A] in
theorem shear_entry : lift (𝟙 A) (0 : A ⟶ B) ≫ (shear f).hom ≫ snd A B = f := by
  simp only [shear,lift_snd,AddMonObj.comp_add,← Category.assoc,lift_fst,
    Category.id_comp,zero_add]

theorem shear_additive [IsAdditive f] : IsAdditive (shear f).hom := by
  apply isAdditive_of_universal
  apply CartesianMonoidalCategory.hom_ext
  · simp only [shear,Category.assoc,lift_fst,AddMonObj.add_comp]
  · simp only [shear,Category.assoc,lift_snd,AddMonObj.add_comp,AddMonObj.comp_add]
    abel

end Colmez.Graph
