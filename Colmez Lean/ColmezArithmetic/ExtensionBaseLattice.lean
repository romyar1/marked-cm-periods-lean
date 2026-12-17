import ColmezArithmetic.StageBaseFrame
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Scalar extension of the integral Lie lattice

Flatness preserves the injection into the ambient coordinates. The description
of the new Lie lattice as a span supplies the other half of the isomorphism.
-/
noncomputable section
open New New.Arakelov NumberField TensorProduct
open scoped Classical TensorProduct
namespace Colmez.HodgeChart
section
variable {R S M N V W : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]

theorem baseChange_of_span (i : M →ₗ[R] V) (j : N →ₗ[S] W)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (u : M →ₗ[R] N) (v : V →ₗ[R] W) (hv : IsBaseChange S v)
    (hu : ∀ x, j (u x) = v (i x))
    (hs : ∀ y, j y ∈ Submodule.span S (Set.range (v.comp i))) :
    IsBaseChange S u := by
  have ht := TensorProduct.isBaseChange R M S
  let f := ht.lift u
  have hf (x) : f (1 ⊗ₜ[R] x) = u x := ht.lift_eq u x
  have h : j.comp f = hv.equiv.toLinearMap.comp (i.baseChange S) := by
    apply ht.algHom_ext
    intro x
    change j (f (1 ⊗ₜ[R] x)) = hv.equiv (1 ⊗ₜ[R] i x)
    rw [hf,hu,hv.equiv_tmul,one_smul]
  have hinj : Function.Injective f := by
    apply Function.Injective.of_comp (f := j)
    change Function.Injective (j.comp f)
    rw [h]
    exact hv.equiv.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap i hi)
  have hsurj : Function.Surjective f := by
    have hle : Submodule.span S (Set.range (v.comp i)) ≤ LinearMap.range (j.comp f) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨_,(congrArg j (hf x)).trans (hu x)⟩
    intro y
    obtain ⟨z,hz⟩ := hle (hs y)
    exact ⟨z,hj hz⟩
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective f ⟨hinj,hsurj⟩) hf

end
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
    (C : HodgeChart L n) (T : Type) [Field T] [NumberField T] [Algebra L T]

abbrev coordinates : (Fin n → L) →ₗ[𝓞 L] (Fin n → T) :=
  (IsScalarTower.toAlgHom (𝓞 L) L T).toLinearMap.compLeft (Fin n)

def latticeMap : C.lattice →ₗ[𝓞 L] (C.extend T).lattice :=
  ((coordinates (L := L) (n := n) T).comp C.lattice.subtype).codRestrict
    ((C.extend T).lattice.restrictScalars (𝓞 L)) fun x => by
      change algebraMap L T ∘ x.val ∈ (C.extend T).lattice
      rw [extend_lattice]
      exact Submodule.subset_span ⟨x.val,x.property,rfl⟩

set_option maxHeartbeats 800000 in
theorem lattice_baseChange : IsBaseChange (𝓞 T) (C.latticeMap T) := by
  have h : Algebra.IsPushout (𝓞 L) (𝓞 T) L T :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors (𝓞 L)) L).mp
      (IsIntegralClosure.isLocalization (𝓞 L) L T (𝓞 T))
  refine baseChange_of_span C.lattice.subtype (C.extend T).lattice.subtype
    Subtype.val_injective Subtype.val_injective _ (coordinates T)
    (h.out.finitePow (Fin n)) (fun _ => rfl) ?_
  intro y
  have he : Set.range ((coordinates (L := L) T).comp C.lattice.subtype) =
      (fun c : Fin n → L => algebraMap L T ∘ c) '' (C.lattice : Set (Fin n → L)) :=
    by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y.val,y.property,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨y,hy⟩,rfl⟩
  rw [he,← C.extend_lattice T]
  exact y.property

end Colmez.HodgeChart
