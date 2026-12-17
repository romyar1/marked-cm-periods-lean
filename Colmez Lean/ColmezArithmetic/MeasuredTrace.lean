import ColmezArithmetic.MeasuredTensor
import ColmezArithmetic.MeasuredDenominators

/-!
# The two local tests on the CM algebra and its scalar dual

Both tests use the same tensor algebra. The scalar-valued linear forms
are exactly the integral dual and the coordinate pairing on the CM
generators is induced by the trace against the codifferent.
-/
noncomputable section
open NumberField Module New.Colmez TensorProduct Finset
open scoped Classical TensorProduct
namespace Colmez.Measured
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L]
    (φ : K →ₐ[ℚ] L) (P : Ideal (𝓞 L))

theorem integralAt_tensor (v : (E →ₐ[ℚ] K) → L) :
    integralAt φ P v ↔ ∃ s : 𝓞 L, s ∉ P ∧ ∃ r : DeRhamFiber E (𝓞 L),
      ∀ ρ, (tensorValues E φ r ρ : L) = (s : L) * v ρ := by
  constructor
  · rintro ⟨s,hs,u,hu,he⟩
    obtain ⟨r,rfl⟩ := (tensorValues_range φ).ge hu
    exact ⟨s,hs,r,he⟩
  · rintro ⟨s,hs,r,he⟩
    exact ⟨s,hs,_,(tensorValues_range φ).le (LinearMap.mem_range_self _ r),he⟩

def tensorField (E : Type) [Field E] [NumberField E] (φ : K →ₐ[ℚ] L) :
    DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] ((E →ₐ[ℚ] K) → L) :=
  LinearMap.pi fun ρ => (Algebra.linearMap (𝓞 L) L).comp
    ((LinearMap.proj ρ).comp (tensorValues E φ))

theorem dualIntegralAt_tensor (f : ((E →ₐ[ℚ] K) → L) →ₗ[L] L) :
    dualIntegralAt φ P f ↔ ∃ s : 𝓞 L, s ∉ P ∧
      ∃ ξ : Dual (𝓞 L) (DeRhamFiber E (𝓞 L)), ∀ r, (ξ r : L) = (s : L) * f (tensorField E φ r) := by
  constructor
  · rintro ⟨s,hs,h⟩
    let g := s • ((f.restrictScalars (𝓞 L)).comp (tensorField E φ))
    have hg (r) : g r ∈ LinearMap.range (Algebra.linearMap (𝓞 L) L) :=
      h ⟨_,(tensorValues_range φ).le (LinearMap.mem_range_self _ r)⟩
    let e := LinearEquiv.ofInjective (Algebra.linearMap (𝓞 L) L) RingOfIntegers.coe_injective
    refine ⟨s,hs,e.symm.toLinearMap.comp (g.codRestrict _ hg),fun r => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨g r,hg r⟩)
  · rintro ⟨s,hs,ξ,h⟩
    refine ⟨s,hs,fun u => ?_⟩
    obtain ⟨r,hr⟩ := (tensorValues_range φ).ge u.property
    exact ⟨ξ r,(h r).trans (by rw [← hr]; rfl)⟩

variable [IsGalois ℚ K] (ρ₀ : E →ₐ[ℚ] K)

include ρ₀ in
theorem codifferent_pair (ξ : Dual ℤ (𝓞 E)) (a : 𝓞 E) :
    (∑ ρ : E →ₐ[ℚ] K, φ (ρ (Codifferent.represent E ξ)) *
      (tensorValues E φ ((1 : 𝓞 L) ⊗ₜ[ℤ] a) ρ : L)) = algebraMap ℤ L (ξ a) := by
  rw [tensorValues_one]
  change (∑ ρ : E →ₐ[ℚ] K, φ (ρ (Codifferent.represent E ξ)) * φ (ρ (a : E))) = _
  simp only [← map_mul,trace_sum φ ρ₀,Codifferent.trace_represent,
    ← IsScalarTower.algebraMap_apply ℤ ℚ L]

end Colmez.Measured
