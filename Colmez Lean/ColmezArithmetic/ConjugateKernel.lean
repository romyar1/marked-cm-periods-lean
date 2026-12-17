import ColmezArithmetic.IntegralIsogeny
import Lib.General.Geometry.GaloisCovers

/-!
# Conjugating the kernel of a morphism on complex points

An isomorphism of the two complex test objects identifies the kernels
by precomposition. No continuity of the field automorphism is needed.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
namespace Colmez
variable {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj B]

theorem complex_test_iso (σ τ : L →+* ℂ) :
    Nonempty (Over.mk (complexBase τ) ≅ Over.mk (complexBase σ)) := by
  obtain ⟨r,hr⟩ := New.exists_ringEquiv_extend rfl σ τ σ.injective τ.injective
  let f := Spec.map (ofHom r.toRingHom)
  have : IsIso f := by
    let e := r.toCommRingCatIso
    change IsIso (Spec.map e.hom)
    infer_instance
  refine ⟨Over.isoMk (asIso f) ?_⟩
  change Spec.map (ofHom r.toRingHom) ≫ complexBase σ = complexBase τ
  simp only [complexBase,← Spec.map_comp,← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun _ => hr _

variable (f : A ⟶ B) [IsAdditive f]

def precompose_kernel {X Y : Over (Spec (of (𝓞 L)))} (g : X ⟶ Y) :
    (compHom f (T := Y)).ker → (compHom f (T := X)).ker :=
  fun z => ⟨g ≫ z.val,by
    have h : z.val ≫ f = 0 := z.prop
    change (g ≫ z.val) ≫ f = 0
    rw [Category.assoc,h,AddMonObj.comp_zero]⟩

def kernel_equiv {X Y : Over (Spec (of (𝓞 L)))} (g : X ≅ Y) :
    (compHom f (T := Y)).ker ≃ (compHom f (T := X)).ker where
  toFun := precompose_kernel f g.hom
  invFun := precompose_kernel f g.inv
  left_inv z := Subtype.ext (g.inv_hom_id_assoc z.val)
  right_inv z := Subtype.ext (g.hom_inv_id_assoc z.val)

theorem kernel_card_conjugate (σ τ : L →+* ℂ) :
    Nat.card (compHom f (T := Over.mk (complexBase σ))).ker =
      Nat.card (compHom f (T := Over.mk (complexBase τ))).ker := by
  obtain ⟨g⟩ := complex_test_iso σ τ
  exact Nat.card_congr (kernel_equiv f g)

end Colmez
