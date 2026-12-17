import ColmezArithmetic.GraphShear

/-!
# Recovering the off-diagonal map after base change
-/
noncomputable section
open New CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Colmez.Graph
variable {S T U : Scheme.{0}} {A B : Over S} [AddObj A] [AddObj B]
    {X Y : Over U} [AddObj X] [AddObj Y]

def first (A B : Over S) [AddObj B] : A ⟶ A ⊗ B := lift (𝟙 A) 0

theorem first_additive : IsAdditive (first A B) := by
  apply isAdditive_of_universal
  apply CartesianMonoidalCategory.hom_ext <;> simp [first,AddMonObj.add_comp]

variable (b : T ⟶ S)

omit [AddObj A] [AddObj B] in
theorem pull_fst (f : A ⟶ B) :
    ((Over.pullback b).map f).left ≫ pullback.fst B.hom b =
      pullback.fst A.hom b ≫ f.left := by
  exact pullback.lift_fst _ _ _

theorem pull_additive (f : A ⟶ B) [IsAdditive f] :
    IsAdditive ((Over.pullback b).map f) := by
  let h := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := A) b
  let k := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := B) b
  have he {Z : Over T} (z : Z ⟶ (Over.pullback b).obj A) :
      k.pointEquiv (z ≫ (Over.pullback b).map f) = h.pointEquiv z ≫ f := by
    apply Over.OverMorphism.ext
    change (z.left ≫ ((Over.pullback b).map f).left) ≫ pullback.fst B.hom b =
      (z.left ≫ pullback.fst A.hom b) ≫ f.left
    rw [Category.assoc,pull_fst,Category.assoc]
  apply isAdditive_of_universal
  apply k.pointEquiv.injective
  rw [map_add,he,he,he,map_add,AddMonObj.add_comp]

def entry (e : (Over.pullback b).obj (A ⊗ B) ≅ (Over.pullback b).obj (A ⊗ B)) :
    (Over.pullback b).obj A ⟶ (Over.pullback b).obj B :=
  (Over.pullback b).map (first A B) ≫ e.hom ≫ (Over.pullback b).map (snd A B)

theorem entry_additive (e : (Over.pullback b).obj (A ⊗ B) ≅ (Over.pullback b).obj (A ⊗ B))
    [IsAdditive e.hom] : IsAdditive (entry b e) := by
  let := first_additive (A := A) (B := B)
  let := pull_additive b (first A B)
  let := pull_additive b (snd A B)
  unfold entry
  infer_instance

variable {i : U ⟶ S} (p : (Over.map i).obj X ⟶ A) (q : (Over.map i).obj Y ⟶ B)

omit [AddObj A] [AddObj B] [AddObj X] [AddObj Y] in
def square : (Over.map i).obj (X ⊗ Y) ⟶ A ⊗ B :=
  lift ((Over.map i).map (fst X Y) ≫ p) ((Over.map i).map (snd X Y) ≫ q)

omit [AddObj A] [AddObj X] in
theorem first_square (hq : IsGroupBaseChange (R := ℤ) i q) :
    (Over.map i).map (first X Y) ≫ square p q = p ≫ first A B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [first,square,Category.assoc,lift_fst,← Functor.map_comp_assoc,
      Category.comp_id]
    rw [(Over.map i).map_id,Category.id_comp]
  · simp only [first,square,Category.assoc,lift_snd,← Functor.map_comp_assoc,AddMonObj.comp_zero]
    exact hq.pointEquiv.map_zero

omit [AddObj A] [AddObj B] [AddObj X] in
theorem shear_square (f : X ⟶ Y) :
    (Over.map i).map (first X Y) ≫ (Over.map i).map (shear f).hom ≫ square p q ≫ snd A B =
      (Over.map i).map f ≫ q := by
  rw [square,lift_snd,← Functor.map_comp_assoc,← Functor.map_comp_assoc]
  rw [first,Category.assoc,shear_entry]

end Colmez.Graph
