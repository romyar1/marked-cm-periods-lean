import SharedLean.CM.ProjectiveDual
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Specialization of a split inclusion

A splitting up to a scalar is enough when that scalar is nonzero in the
residue field. The equivariance calculation works for an arbitrary
family of operators, whether or not the chosen splitting intertwines it.
-/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace SharedLean.CM
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem quotient_baseChange (P : Ideal R) :
    IsBaseChange (R ⧸ P) (P • ⊤ : Submodule R M).mkQ := by
  let e : ((R ⧸ P) ⊗[R] M) ≃ₗ[R ⧸ P] M ⧸ (P • ⊤ : Submodule R M) :=
    (quotTensorEquivQuotSMul M P).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  apply IsBaseChange.of_equiv e
  intro x
  exact quotTensorEquivQuotSMul_mk_one_tmul P x

variable {k V N W : Type*} [Field k] [Algebra R k]
    [AddCommGroup N] [Module R N]
    [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower R k V]
    [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower R k W]
    {j : M →ₗ[R] V} {u : N →ₗ[R] W}

/-- A multiple of a retraction specializes to an actual retraction
at primes avoiding the multiplier. -/
theorem injective_lift_of_splitting (h : IsBaseChange k j) (hu : IsBaseChange k u)
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) {d : R} (hd : algebraMap R k d ≠ 0)
    (hs : ∀ x, g (f x) = d • x) : Function.Injective (h.lift (u ∘ₗ f)) := by
  let G := hu.lift (j ∘ₗ g)
  have he : G ∘ₗ h.lift (u ∘ₗ f) = algebraMap R k d • LinearMap.id := by
    apply h.algHom_ext
    intro x
    simp only [G,LinearMap.comp_apply,h.lift_eq,hu.lift_eq,hs, map_smul,
      LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]
  intro x y heq
  have hh := congrArg G heq
  change (G ∘ₗ h.lift (u ∘ₗ f)) x = (G ∘ₗ h.lift (u ∘ₗ f)) y at hh
  rw [he, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply] at hh
  exact smul_right_injective _ hd hh

theorem intertwines_lift (h : IsBaseChange k j) (f : M →ₗ[R] N)
    (a : End R M) (b : End R N) (A : End k V) (B : End k W)
    (he : ∀ x, f (a x) = b (f x)) (ha : ∀ x, A (j x) = j (a x))
    (hb : ∀ y, B (u y) = u (b y)) (v : V) :
    h.lift (u ∘ₗ f) (A v) = B (h.lift (u ∘ₗ f) v) := by
  suffices h.lift (u ∘ₗ f) ∘ₗ A = B ∘ₗ h.lift (u ∘ₗ f) from LinearMap.congr_fun this v
  apply h.algHom_ext
  intro x
  simp only [LinearMap.comp_apply, ha, h.lift_eq, hb, he]

theorem dual_intertwines (h : IsBaseChange k j) (a : End R M) (A : End k V)
    (ha : ∀ x, A (j x) = j (a x)) (ξ : Dual R M) :
    A.dualMap (h.toDual ξ) = h.toDual (a.dualMap ξ) := by
  apply h.algHom_ext
  intro x
  change h.toDual ξ (A (j x)) = _
  rw [ha,h.toDual_comp_apply,h.toDual_comp_apply]
  rfl

end SharedLean.CM
