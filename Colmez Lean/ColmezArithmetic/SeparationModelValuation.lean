import ColmezArithmetic.SeparationModelArc

/-!
# Lifting the division-field embedding to the valuation ring

The valuation ring of the arc already contains a number field.
All algebraic numbers in ℂ are therefore integral over it. This
gives a unique compatible lift of the division field to the arc.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum

theorem lift_numbers {O : Type} [CommRing O] [ValuativeArc O]
    (j : ℚ →+* O) {k : Type} [Field k] [NumberField k] (β : k →+* ℂ) :
    ∃ g : k →+* O, (algebraMap O ℂ).comp g = β := by
  let _ := j.toAlgebra
  let _ : IsScalarTower ℚ O ℂ := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ) ((algebraMap O ℂ).comp j)) q
  let m := algebraMap O ℂ
  have h (x : k) : β x ∈ m.range := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    exact ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map β.toRatAlgHom).tower_top
  let e : O ≃+* m.range := RingEquiv.ofBijective m.rangeRestrict
    ⟨fun _ _ he => IsFractionRing.injective O ℂ (congrArg Subtype.val he),m.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (β.codRestrict m.range h),RingHom.ext fun x =>
    congrArg Subtype.val (e.apply_symm_apply (β.codRestrict m.range h x))⟩

attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
namespace PowerBase.FibreMap
variable {D : PowerBase 1} {E : Type} [Field E] [CMType E]
    {X : PullbackModel E 1 D.Sections D.J} (b : D.FibreMap X)
    {k : Type} [Field k] [NumberField k] (f : D.k →+* k) (β : k →+* ℂ)

theorem lift_base (h : β.comp f = b.embedding) :
    ∃ α : Spec (of X.O) ⟶ Spec (of k), α ≫ specMap f = b.base ∧
      (algebraMap X.O ℂ).comp (Spec.preimage α).hom = β ∧
      X.arc.genericPt ≫ α = specMap β := by
  obtain ⟨g,hg⟩ := lift_numbers ((Spec.preimage b.base).hom.comp (algebraMap ℚ D.k)) β
  have hf : g.comp f = (Spec.preimage b.base).hom := by
    refine RingHom.ext fun x => IsFractionRing.injective X.O ℂ ?_
    rw [← hg] at h
    exact RingHom.congr_fun h x
  refine ⟨specMap g,?_,?_,?_⟩
  · change Spec.map (ofHom g) ≫ Spec.map (ofHom f) = _
    rw [← Spec.map_comp,show ofHom f ≫ ofHom g = Spec.preimage b.base from
      CommRingCat.hom_ext hf, Spec.map_preimage]
  · rw [Spec.preimage_map]
    exact hg
  · rw [ValuativeArc.genericPt_eq,← hg]
    exact (Spec.map_comp _ _).symm

end PowerBase.FibreMap
end Colmez.Vacuum
