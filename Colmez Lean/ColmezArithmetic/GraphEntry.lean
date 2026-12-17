import ColmezArithmetic.GraphPullback

/-!
# The descended entry agrees with the original homomorphism

A comparison of product fibres over a larger field determines the
off-diagonal homomorphism on every source point after base change.
-/
noncomputable section
open New CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Colmez.Graph
variable {S T U : Scheme.{0}} {A B : Over S} [AddObj B]
    {X Y : Over U} [AddObj Y] {i : U ⟶ S} {j : U ⟶ T} {b : T ⟶ S}
    (p : (Over.map i).obj X ⟶ A) (q : (Over.map i).obj Y ⟶ B)

theorem first_compare (hq : IsGroupBaseChange (R := ℤ) i q)
    {d : (Over.map j).obj (X ⊗ Y) ⟶ (Over.pullback b).obj (A ⊗ B)}
    (hd : d.left ≫ pullback.fst (A ⊗ B).hom b = (square p q).left)
    {a : (Over.map j).obj X ⟶ (Over.pullback b).obj A}
    (ha : a.left ≫ pullback.fst A.hom b = p.left) :
    a ≫ (Over.pullback b).map (first A B) = (Over.map j).map (first X Y) ≫ d := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (a.left ≫ ((Over.pullback b).map (first A B)).left) ≫ pullback.fst (A ⊗ B).hom b =
      ((first X Y).left ≫ d.left) ≫ pullback.fst (A ⊗ B).hom b
    rw [Category.assoc,pull_fst,← Category.assoc,ha,Category.assoc (first X Y).left,hd]
    exact congrArg Over.Hom.left (first_square p q hq).symm
  · exact (Over.w _).trans (Over.w _).symm

theorem entry_compare (hq : IsGroupBaseChange (R := ℤ) i q)
    (f : X ⟶ Y)
    {d d' : (Over.map j).obj (X ⊗ Y) ⟶ (Over.pullback b).obj (A ⊗ B)}
    (hd : d.left ≫ pullback.fst (A ⊗ B).hom b = (square p q).left)
    (hd' : d'.left ≫ pullback.fst (A ⊗ B).hom b =
      ((Over.map i).map (shear f).hom ≫ square p q).left)
    {e : (Over.pullback b).obj (A ⊗ B) ≅ (Over.pullback b).obj (A ⊗ B)}
    (he : d ≫ e.hom = d')
    {a : (Over.map j).obj X ⟶ (Over.pullback b).obj A}
    (ha : a.left ≫ pullback.fst A.hom b = p.left) :
    (a ≫ entry b e).left ≫ pullback.fst B.hom b = f.left ≫ q.left := by
  rw [entry,← Category.assoc,first_compare p q hq hd ha,Category.assoc,← Category.assoc d,he]
  change ((first X Y).left ≫ d'.left ≫ ((Over.pullback b).map (snd A B)).left) ≫
    pullback.fst B.hom b = _
  rw [Category.assoc,Category.assoc,pull_fst,← Category.assoc d'.left,hd']
  have h := congrArg Over.Hom.left (shear_square p q f)
  simp only [Over.comp_left,Over.map_map_left,Category.assoc] at h ⊢
  exact h

end Colmez.Graph
