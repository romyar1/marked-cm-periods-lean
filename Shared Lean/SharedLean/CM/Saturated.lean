import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Saturated submodules over Dedekind rings

A torsion-free quotient of a finite module is projective over a
Dedekind domain. Lifting the identity of the quotient gives a
retraction of the original inclusion.
-/
noncomputable section
open Module
namespace SharedLean.CM
variable {R M H : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H] [Module.Finite R H]

theorem saturated_retraction (j : M →ₗ[R] H) (hj : Function.Injective j)
    (ht : Module.IsTorsionFree R (H ⧸ LinearMap.range j)) :
    ∃ r : H →ₗ[R] M, ∀ x, r (j x) = x := by
  let N := LinearMap.range j
  have : Module.FinitePresentation R (H ⧸ N) := Module.finitePresentation_of_finite _ _
  have : Projective R (H ⧸ N) := Module.Flat.projective_of_finitePresentation
  obtain ⟨s,hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  let p : H →ₗ[R] H := LinearMap.id - s ∘ₗ N.mkQ
  have hp (y : H) : p y ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change N.mkQ (y - s (N.mkQ y)) = 0
    rw [map_sub, show N.mkQ (s (N.mkQ y)) = N.mkQ y from LinearMap.congr_fun hs _, sub_self]
  let e := LinearEquiv.ofInjective j hj
  refine ⟨e.symm.toLinearMap ∘ₗ p.codRestrict N hp,fun x => ?_⟩
  have hx : N.mkQ (j x) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x,rfl⟩
  have hpx : p.codRestrict N hp (j x) = e x := by
    apply Subtype.ext
    change j x - s (N.mkQ (j x)) = j x
    rw [hx,map_zero,sub_zero]
  rw [LinearMap.comp_apply,hpx,LinearEquiv.coe_coe,e.symm_apply_apply]

end SharedLean.CM
