import Lib.Shimura.WeakNeron.TorsionPolarization.AffineSection
import New.Derivatives.Vacuum.SpecialFibreThetaAction

/-!
# Opposite translates give affine nonvanishing opens

For a section s of a parallelogram line L with affine nonvanishing
open U, the product of s translated by a and by −a is a section of
L². Its nonvanishing open is the intersection of the corresponding
translates of U, hence affine. Such opens cover all geometric points.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat New New.Variety
open New.WeakNeron.TorsionPolarization ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory
namespace Colmez.Projectivity
variable {k : Type} [Field k] {B : Over (Spec (of k))} [IsAbelianScheme B] {I : Type}
    (L : LineBundle B.left I) (s : L.H0 k) (U : B.left.Opens)

/-- Testing at all field-valued points suffices to identify an open. -/
def FieldLocus (L : LineBundle B.left I) (s : L.H0 k) (U : B.left.Opens) : Prop :=
  ∀ i (K : Type) [Field K] (t : Spec (of K) ⟶ B.left), LandsIn t (L.opens i) →
    (LandsIn t U ↔ IsUnit (s.val i _ t))

private theorem translate_iso (a : 𝟙_ _ ⟶ B) : IsIso (translation a).left := by
  let e : B ≅ B :=
    { hom := translation a
      inv := translation (-a)
      hom_inv_id := by simp [translation,comp_add,AddGrpObj.comp_neg]
      inv_hom_id := by simp [translation,comp_add,AddGrpObj.comp_neg] }
  exact ((Over.forget _).mapIso e).isIso_hom

set_option maxHeartbeats 1100000 in
theorem translated_section (hp : L.picClass.ParallelogramLaw) (hs : NonvanishingOn L s.val U)
    (a : 𝟙_ _ ⟶ B) :
    ∃ w : (L.pow 2).H0 k, FieldLocus (L.pow 2) w
      (((translation (-a)).left ⁻¹ᵁ U) ⊓ ((translation a).left ⁻¹ᵁ U)) := by
  let maps : Fin 2 → (B.left ⟶ B.left) :=
    ![(translation (-a)).left,(translation a).left]
  let D := LineBundle.pi fun b => L.pull (maps b)
  have hc : (L.pow 2).picClass = D.picClass.pull (𝟙 B.left) := by
    simpa [D,maps,Fin.sum_univ_two,Pic.atPoint] using (balanced_translate_class L hp a 1).symm
  obtain ⟨Φ,u,hu,hΦ⟩ := exists_isSectionLift (𝟙 B) hc
  let v := productOfPullbacks (A := B) L maps s.property.1
  refine ⟨Φ v,fun i K _ t ht => ?_⟩
  obtain ⟨j,hj⟩ := D.exists_landsIn t
  have hj' : LandsIn (t ≫ 𝟙 B.left) (D.opens j) := by simpa using hj
  have hunit := hu.2 (i,j) _ t (landsIn_inf.mpr ⟨ht,landsIn_preimage.mpr hj'⟩)
  rw [hΦ v i j _ _ ht hj',Over.id_left,Category.comp_id,IsUnit.mul_iff, and_iff_right hunit]
  have hmem (b : Fin 2) : LandsIn (t ≫ maps b) (L.opens (j b)) :=
    landsIn_preimage.mp ((landsIn_iInf _).mp hj b)
  have hv : v.val j _ t = ∏ b, s.val (j b) _ (t ≫ maps b) := ite_eq_left hj
  rw [hv, Fin.prod_univ_two,IsUnit.mul_iff,← hs _ _ _ (hmem 0),← hs _ _ _ (hmem 1),
    landsIn_inf,landsIn_preimage,landsIn_preimage]
  rfl

variable [IsAlgClosed k]

set_option maxHeartbeats 1100000 in
theorem affine_near_point (hp : L.picClass.ParallelogramLaw) (hs : NonvanishingOn L s.val U)
    (ha : IsAffineOpen U) (hn : (U : Set B.left).Nonempty) (o : 𝟙_ _ ⟶ B) :
    ∃ (w : (L.pow 2).H0 k) (W : B.left.Opens),
      IsAffineOpen W ∧ FieldLocus (L.pow 2) w W ∧ LandsIn o.left W := by
  have : B.left.IsSeparated := by
    rw [B.left.isSeparated_iff, ← terminal.comp_from B.hom]
    infer_instance
  obtain ⟨x,hx⟩ := exists_point_mem B U.isOpen.isLocallyClosed hn
  have hx' : LandsIn x.left U := landsIn_iff_mem.mpr (by
    rw [Subsingleton.elim (IsLocalRing.closedPoint k) (default : Spec (of k))]
    exact hx)
  obtain ⟨i,hi⟩ := L.exists_landsIn x.left
  obtain ⟨a,h₁,h₁',h₂,h₂'⟩ := exists_translated_opposite_nonzero L o s.property.1 hi
    ((hs i _ _ hi).mp hx').ne_zero (one_ne_zero : (1 : ℕ) ≠ 0)
  rw [one_smul] at h₂ h₂'
  obtain ⟨w,hw⟩ := translated_section L s U hp hs a
  have := translate_iso a
  have := translate_iso (-a)
  refine ⟨w,_,(ha.preimage (translation (-a)).left).inf (ha.preimage (translation a).left),
    hw,landsIn_inf.mpr ⟨landsIn_preimage.mpr ?_,landsIn_preimage.mpr ?_⟩⟩
  · have he : o.left ≫ (translation (-a)).left = (-a + o).left := by
      rw [← Over.comp_left]
      simp [translation,comp_add,add_comm]
    rw [he]
    exact (hs i _ _ h₂).mpr h₂'.isUnit
  · have he : o.left ≫ (translation a).left = (a + o).left := by
      rw [← Over.comp_left]
      simp [translation,comp_add,add_comm]
    rw [he]
    exact (hs i _ _ h₁).mpr h₁'.isUnit

end Colmez.Projectivity
