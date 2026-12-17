import Lib.CM.Colmez.CMSectionNeronFibre

/-!
# Extending a descended generic map to the rings of integers

Use the same generic fibre for both ways around the base change
square. This retains the specified complex map under Néron extension.
-/
noncomputable section
open New New.Arakelov New.ModelDescent CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CommRingCat NumberField
namespace Colmez.Graph
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    (φ : L →+* K) (A B : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] [IsAbelianScheme B]

abbrev generic := (Over.pullback (genericBase L)).obj A
abbrev genericOver := (Over.pullback (specMap φ)).obj (generic A)
abbrev integralOver := (Over.pullback (intBaseHom φ)).obj A

theorem generic_square :
    genericBase K ≫ intBaseHom φ = specMap φ ≫ genericBase L :=
  (spMap_comp_eq (show (algebraMap (𝓞 K) K).comp (ringHomInt φ) =
      φ.comp (algebraMap (𝓞 L) L) from RingHom.ext fun _ => rfl)).trans
    (spMap_comp_eq rfl).symm

set_option maxHeartbeats 900000 in
theorem generic_projection :
    ∃ p : (Over.map (genericBase K)).obj (genericOver φ A) ⟶ integralOver φ A,
      IsGroupBaseChange (R := ℤ) (genericBase K) p ∧
        p.left ≫ pullback.fst A.hom (intBaseHom φ) =
          pullback.fst (generic A).hom (specMap φ) ≫ pullback.fst A.hom (genericBase L) := by
  obtain ⟨_,h,hp⟩ := compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := generic A) (specMap φ))
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := A) (genericBase L))
  obtain ⟨p,hs,he⟩ := factor_linear_base_change (genericBase K) (intBaseHom φ) (generic_square φ) h
  exact ⟨p,hs,he.trans hp⟩

set_option maxHeartbeats 1400000 in
theorem extend_hom (g : genericOver φ A ⟶ genericOver φ B) [IsAdditive g] :
    ∃ (p : (Over.map (genericBase K)).obj (genericOver φ A) ⟶ integralOver φ A)
      (h : integralOver φ A ⟶ integralOver φ B), IsAdditive h ∧
      IsGroupBaseChange (R := ℤ) (genericBase K) p ∧
      p.left ≫ pullback.fst A.hom (intBaseHom φ) =
        pullback.fst (generic A).hom (specMap φ) ≫ pullback.fst A.hom (genericBase L) ∧
      p.left ≫ h.left ≫ pullback.fst B.hom (intBaseHom φ) =
        g.left ≫ pullback.fst (generic B).hom (specMap φ) ≫ pullback.fst B.hom (genericBase L) := by
  obtain ⟨p,hp,he⟩ := generic_projection φ A
  obtain ⟨q,hq,hd⟩ := generic_projection φ B
  obtain ⟨h,⟨ha,hg⟩,_⟩ := @existsUnique_abelian_hom_numberField K _ _
    (integralOver φ A) (integralOver φ B) _ _ (genericOver φ A) (genericOver φ B) _ _ p q
    (IsGroupBaseChange.forgetAction _ _ hp) (IsGroupBaseChange.forgetAction _ _ hq) g inferInstance
  refine ⟨p,h,ha,hp,he,?_⟩
  have hleft : p.left ≫ h.left = g.left ≫ q.left := congrArg Over.Hom.left hg
  rw [← Category.assoc,hleft,Category.assoc,hd]

end Colmez.Graph
