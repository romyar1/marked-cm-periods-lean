import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Duals of finite projective modules commute with scalar extension

Restrict the universal property of base change along a split pair.
A finite projective module is a retract of a finite free module. This
also works for residue fields at primes where no global basis exists.
-/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace SharedLean.CM
variable {R S M N V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]

theorem baseChange_retract {j : M →ₗ[R] V} {k : N →ₗ[R] W} (h : IsBaseChange S k)
    (i : M →ₗ[R] N) (p : N →ₗ[R] M) (s : V →ₗ[S] W) (q : W →ₗ[S] V)
    (hi : ∀ x, p (i x) = x) (hs : ∀ v, q (s v) = v)
    (he : ∀ x, s (j x) = k (i x)) (hf : ∀ y, q (k y) = j (p y)) :
    IsBaseChange S j := by
  apply IsBaseChange.of_lift_unique
  intro T _ _ _ _ g
  refine ⟨(h.lift (g ∘ₗ p)) ∘ₗ s, ?_, ?_⟩
  · exact LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, he, h.lift_eq, hi]
  · intro f hfg
    have H : f ∘ₗ q = h.lift (g ∘ₗ p) := by
      apply h.algHom_ext
      intro y
      rw [LinearMap.comp_apply,hf,h.lift_eq]
      exact LinearMap.congr_fun hfg (p y)
    rw [← H]
    exact LinearMap.ext fun v => by simp only [LinearMap.comp_apply,hs]

theorem projective_dual_baseChange [Module.Finite R M] [Module.Projective R M]
    {j : M →ₗ[R] V} (h : IsBaseChange S j) : IsBaseChange S h.toDual := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i,hi⟩ := Module.projective_lifting_property p LinearMap.id hp
  let k := TensorProduct.mk R S (Fin n → R) 1
  have hk : IsBaseChange S k := TensorProduct.isBaseChange _ _ _
  let q := hk.lift (j ∘ₗ p)
  let s := h.lift (k ∘ₗ i)
  have hq (y) : q (k y) = j (p y) := hk.lift_eq _ _
  have hs (x) : s (j x) = k (i x) := h.lift_eq _ _
  have hid (x) : p (i x) = x := LinearMap.congr_fun hi x
  have hqs : q ∘ₗ s = LinearMap.id := by
    apply h.algHom_ext
    intro x
    rw [LinearMap.comp_apply, hs, hq, hid, LinearMap.id_apply]
  refine baseChange_retract hk.dual p.dualMap i.dualMap q.dualMap s.dualMap ?_ ?_ ?_ ?_
  · intro f
    exact LinearMap.ext fun x => congrArg f (hid x)
  · intro f
    exact LinearMap.ext fun v => congrArg f (LinearMap.congr_fun hqs v)
  · intro f
    apply hk.algHom_ext
    intro y
    change h.toDual f (q (k y)) = _
    rw [hq, h.toDual_comp_apply, hk.toDual_comp_apply]
    rfl
  · intro f
    apply h.algHom_ext
    intro x
    change hk.toDual f (s (j x)) = _
    rw [hs, hk.toDual_comp_apply, h.toDual_comp_apply]
    rfl

end SharedLean.CM
