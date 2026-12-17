import ColmezArithmetic.ExtensionBaseCodifferent

/-!
# The dual of the integral CM algebra

After base change the codifferent is an invertible module over the
tensor algebra. Under the resulting isomorphism to the scalar dual,
multiplication by a CM integer corresponds to precomposition.
-/
noncomputable section
open NumberField Module TensorProduct SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.Codifferent
variable (E R : Type) [Field E] [NumberField E] [CommRing R]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

abbrev line := (DeRhamFiber E R) ⊗[𝓞 E] (lattice E)

set_option maxHeartbeats 1500000 in
theorem dualLine :
    ∃ F : Dual R (DeRhamFiber E R) ≃ₗ[R] line E R,
      ∀ (a : 𝓞 E) ξ, F (ξ ∘ₗ deRhamAction E R a) = ((1 : R) ⊗ₜ[ℤ] a) • F ξ := by
  let D := DeRhamFiber E R
  have h := TensorProduct.isBaseChange ℤ (𝓞 E) R
  have hu := projective_dual_baseChange h
  have : Algebra.IsPushout ℤ R (𝓞 E) D := ⟨h⟩
  let K := AlgebraTensorModule.congr (LinearEquiv.refl R R) (identification E)
  let G := (Algebra.IsPushout.cancelBaseChange ℤ R (𝓞 E) D (lattice E)).symm
  let F := (hu.equiv.symm.trans K).trans G
  have he (ξ) : F (h.toDual ξ) = (1 : D) ⊗ₜ[𝓞 E] (identification E ξ) := by
    change G (K (hu.equiv.symm (h.toDual ξ))) = _
    rw [hu.equiv_symm_apply]
    change G ((1 : R) ⊗ₜ[ℤ] identification E ξ) = _
    rw [show G _ = _ from Algebra.IsPushout.cancelBaseChange_symm_tmul
      ℤ R (𝓞 E) D (lattice E) 1 (identification E ξ),map_one]
  refine ⟨F,fun a ξ => ?_⟩
  let a₀ := LinearMap.mulLeft ℤ a
  let A := deRhamAction E R a
  have ha (x) : A (TensorProduct.mk ℤ R (𝓞 E) 1 x) =
      TensorProduct.mk ℤ R (𝓞 E) 1 (a₀ x) := by
    change ((1 : R) ⊗ₜ[ℤ] a) * ((1 : R) ⊗ₜ[ℤ] x) = (1 : R) ⊗ₜ[ℤ] (a * x)
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  suffices F.toLinearMap ∘ₗ A.dualMap = ((1 : R) ⊗ₜ[ℤ] a) • F.toLinearMap from
    LinearMap.congr_fun this ξ
  apply hu.algHom_ext
  intro y
  change F (A.dualMap (h.toDual y)) = ((1 : R) ⊗ₜ[ℤ] a) • F (h.toDual y)
  rw [HodgeChart.extend_dual h a₀ A ha,he,he]
  change (1 : D) ⊗ₜ[𝓞 E] identification E (y ∘ₗ LinearMap.mulLeft ℤ a) =
    algebraMap (𝓞 E) D a • ((1 : D) ⊗ₜ[𝓞 E] identification E y)
  rw [identification_mul,algebraMap_smul,TensorProduct.tmul_smul]

end Colmez.Codifferent
