import ColmezArithmetic.SeparationModelInversion

/-!
# Descent of a complex division point

The image of the finite kernel algebra in the complex numbers
is a finite-dimensional domain over the field of definition, hence
a number field. This one image ring suffices for a marked point.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum

variable {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of K))} [IsAbelianScheme A] {β : K →+* ℂ}

set_option maxHeartbeats 1050000 in
theorem descends_kernel (g : A ⟶ A) (hg : AlgebraicGeometry.IsFinite g.left)
    (x : Over.mk (specMap β) ⟶ A) (hx : x ≫ g = 0) :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (f : K →+* k) (e : k →+* ℂ)
      (t : Spec (of k) ⟶ A.left), e.comp f = β ∧ t ≫ A.hom = specMap f ∧
      specMap e ≫ t = x.left := by
  let _ := β.toAlgebra
  obtain ⟨S,i,hi⟩ := exists_finite_kernel_ring hg
  obtain ⟨s,hs⟩ := hi.exists_comp_eq x hx
  obtain ⟨a,ha⟩ := Spec.map_surjective s.left
  have hc : a.hom.comp (algebraMap K S) = β := by
    apply_fun (fun r => specMap r) using fun _ _ h =>
      congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    change Spec.map (ofHom (algebraMap K S) ≫ a) = _
    rw [Spec.map_comp,ha]
    exact Over.w s
  let u : S →ₐ[K] ℂ := { toRingHom := a.hom, commutes' := RingHom.congr_fun hc }
  have : Module.Finite K S := hi.finite
  have : Module.Finite K u.range :=
    Module.Finite.of_surjective u.rangeRestrict.toLinearMap u.rangeRestrict_surjective
  let _ := fieldOfFiniteDimensional K u.range
  let _ := NumberField.of_module_finite K u.range
  let e : u.range →+* ℂ := u.range.val.toRingHom
  let y : Spec (of u.range) ⟶ A.left := specMap u.rangeRestrict.toRingHom ≫ i.left
  refine ⟨u.range,inferInstance,inferInstance,algebraMap K u.range,e,y,?_,?_,?_⟩
  · rfl
  · unfold y
    rw [Category.assoc,Over.w]
    change Spec.map (ofHom u.rangeRestrict.toRingHom) ≫ Spec.map (ofHom (algebraMap K S)) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext u.rangeRestrict.commutes))
  · change specMap e ≫ specMap u.rangeRestrict.toRingHom ≫ i.left = _
    rw [← Category.assoc,show specMap e ≫ specMap u.rangeRestrict.toRingHom = Spec.map a from
      (Spec.map_comp _ _).symm,ha,← Over.comp_left,hs]

end Colmez.Vacuum
