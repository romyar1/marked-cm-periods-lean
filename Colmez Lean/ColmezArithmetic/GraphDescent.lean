import ColmezArithmetic.GraphProduct
import ColmezArithmetic.GraphEntry
import Lib.CM.Colmez.CMSectionNeronFibre
import New.Derivatives.Vacuum.ComplexStableProduct

/-!
# Exact descent of a homomorphism between complex abelian varieties

Starting from models of the two varieties over a number field, apply
descent for isomorphisms to the shear on the product. Reading the second
coordinate on the first axis recovers the given complex homomorphism
over a finite extension with the prescribed embedding.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CategoryTheory.Limits CommRingCat NumberField
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Graph
variable {L : Type} [Field L] [NumberField L] {i : L →+* ℂ}
    {A B : Over (Spec (of L))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of ℂ))} [IsAbelianScheme X] [IsAbelianScheme Y]
    {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    {p : (Over.map (specMap i)).obj X ⟶ A} {q : (Over.map (specMap i)).obj Y ⟶ B}

set_option maxHeartbeats 1600000 in
theorem descend (u : Uniformisation X V) (v : Uniformisation Y W)
    (hp : IsGroupBaseChange (R := ℤ) (specMap i) p)
    (hq : IsGroupBaseChange (R := ℤ) (specMap i) q) (f : X ⟶ Y) [IsAdditive f] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (φ : L →+* F),
      F.val.toRingHom.comp φ = i ∧
      ∃ g : (Over.pullback (specMap φ)).obj A ⟶ (Over.pullback (specMap φ)).obj B,
        IsAdditive g ∧ ∀ a : (Over.map (specMap F.val.toRingHom)).obj X ⟶
            (Over.pullback (specMap φ)).obj A,
          a.left ≫ pullback.fst A.hom (specMap φ) = p.left →
          (a ≫ g).left ≫ pullback.fst B.hom (specMap φ) = f.left ≫ q.left := by
  let := shear_additive f
  have h : IsGroupBaseChange (R := ℤ) (specMap i) (square p q) := hp.tensor hq
  obtain ⟨F,hF,φ,hφ,e,hl,_,d,d',_,_,hd,hd',he⟩ :=
    exists_numberField_linearIso_of_complexIso i (A ⊗ B) (A ⊗ B) (X ⊗ Y) (product u v)
      h (h.precomp_iso (shear f))
  let := hl.toIsAddMonHom
  exact ⟨F,hF,φ,hφ,entry (specMap φ) e,entry_additive _ e,
    fun _ ha => entry_compare p q hq f hd hd' he ha⟩

end Colmez.Graph
