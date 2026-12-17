import ColmezArithmetic.GraphGenericLine
import ColmezArithmetic.GraphRestrict
import ColmezArithmetic.ConjDescend

/-!
# The complex fibre and the generic class after extending coefficients

The comparison of complex fibres identifies the exponentials, and the
pullback of a rational Picard class is rational over the enlarged field.
-/
noncomputable section
open New New.Arakelov New.Variety New.ModelDescent CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CommRingCat NumberField
namespace Colmez.Graph
open Vacuum.Refinement
variable {L T : Type} [Field L] [NumberField L] [Field T] [NumberField T]
    (φ : L →+* T) (σ : T →+* ℂ) (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A]

set_option maxHeartbeats 1300000 in
theorem comparison_iso :
    ∃ i : fibre σ (integralOver φ A) ≅ fibre (σ.comp φ) A, IsAdditive i.hom ∧
      i.hom.left ≫ (projection (σ.comp φ) A).left =
        (projection σ (integralOver φ A)).left ≫ pullback.fst A.hom (intBaseHom φ) := by
  have h := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase (σ.comp φ))
  obtain ⟨p,hp,he⟩ := factor_linear_base_change _ _ (complexBase_comp_intBaseHom φ σ) h
  have q := isGroupBaseChange_counit (O := ℤ) (A := integralOver φ A) (complexBase σ)
  obtain ⟨i,hi,eq⟩ := Vacuum.SignedPower.change_iso q hp
  refine ⟨i,hi.toIsAddMonHom,?_⟩
  rw [← he,← Category.assoc,eq]

def downGeneric : (generic (integralOver φ A)).left ⟶ (generic A).left :=
  pullback.lift (pullback.fst (integralOver φ A).hom (genericBase T) ≫
      pullback.fst A.hom (intBaseHom φ)) ((generic (integralOver φ A)).hom ≫ specMap φ) (by
    rw [Category.assoc,pullback.condition,← Category.assoc]
    change (pullback.fst (integralOver φ A).hom (genericBase T) ≫ (integralOver φ A).hom) ≫
      intBaseHom φ = _
    rw [pullback.condition,Category.assoc,generic_square,← Category.assoc]
    rfl)

variable {A}

set_option maxHeartbeats 1350000 in
theorem comparison_generic {i : fibre σ (integralOver φ A) ⟶ fibre (σ.comp φ) A}
    (hi : i.left ≫ (projection (σ.comp φ) A).left =
      (projection σ (integralOver φ A)).left ≫ pullback.fst A.hom (intBaseHom φ)) :
    i.left ≫ (genericProjection (σ.comp φ) A).left =
      (genericProjection σ (integralOver φ A)).left ≫ downGeneric φ A := by
  apply pullback.hom_ext
  · rw [Category.assoc,genericProjection_fst,hi,Category.assoc,downGeneric,
      pullback.lift_fst,← Category.assoc,genericProjection_fst]
  · rw [Category.assoc,Category.assoc,downGeneric,pullback.lift_snd]
    change i.left ≫ (genericProjection (σ.comp φ) A).left ≫ (generic A).hom = _
    rw [Over.w,← Category.assoc (genericProjection σ (integralOver φ A)).left,Over.w]
    change i.left ≫ (fibre (σ.comp φ) A).hom ≫ specMap (σ.comp φ) =
      ((fibre σ (integralOver φ A)).hom ≫ specMap σ) ≫ specMap φ
    rw [← Category.assoc,Over.w,Category.assoc,spMap_comp_eq rfl]

set_option maxHeartbeats 1100000 in
theorem comparison_point {E : Type} [Field E] [NumberField E] [ModuleObj (𝓞 E) A]
    {n : ℕ} {e : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e (σ.comp φ) Λ)
    {i : fibre σ (integralOver φ A) ⟶ fibre (σ.comp φ) A}
    (hi : i.left ≫ (projection (σ.comp φ) A).left =
      (projection σ (integralOver φ A)).left ≫ pullback.fst A.hom (intBaseHom φ))
    (z : Fin n → ℂ) :
    (U.baseChange φ σ).fibreMap z ≫ i = U.fibreMap z := by
  let := φ.toAlgebra
  let W : CMExponential (integralOver φ A) (fun k => φ.toRatAlgHom.comp (e k)) σ Λ :=
    U.baseChange φ σ
  have hw : (W.fibreMap z).left ≫ (projection σ (integralOver φ A)).left = (W.u z).left :=
    W.fibre_left z
  apply pointMap.injective
  apply Over.OverMorphism.ext
  rw [pointMap_left,CMExponential.point_fibre]
  change ((W.fibreMap z).left ≫ i.left) ≫
    (projection (σ.comp φ) A).left = (U.u z).left
  rw [Category.assoc,hi,← Category.assoc,hw]
  exact U.baseChange_point φ σ z

end Colmez.Graph
