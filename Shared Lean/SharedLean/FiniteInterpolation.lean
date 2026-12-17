import SharedLean.ScalarRelations

/-!
# Global linear interpolation from finite quotients

If every finite collection of functions descends to a common quotient
with a linear functional giving their prescribed values, one functional
on the original function space gives all those values simultaneously.
Neither the indexing type nor the original set needs to be finite.
-/
noncomputable section
open Finset
namespace SharedLean
open scoped Classical
universe v
variable {X ι K : Type*} [Field K] (u : ι → X → K) (w : ι → K)

theorem interpolate_quotients
    (h : ∀ s : Finset ι, ∃ (Y : Type v) (q : X → Y) (_ : Function.Surjective q)
        (P : (Y → K) →ₗ[K] K), ∀ i ∈ s, ∃ f : Y → K, u i = f ∘ q ∧ P f = w i) :
    ∃ P : (X → K) →ₗ[K] K, ∀ i, P (u i) = w i := by
  have h' : ScalarRelations.Respects u w := by
    intro s c he
    obtain ⟨Y,q,hq,P,hP⟩ := h s
    choose f hf hp using (fun i : ↥s => hP i i.property)
    have hz : ∑ i ∈ s.attach, c i • f i = 0 := by
      funext y
      obtain ⟨x,rfl⟩ := hq y
      have hi (i : ↥s) : f i (q x) = u i x := congrFun (hf i).symm x
      change (LinearMap.proj (R := K) (φ := fun _ : Y => K) (q x))
        (∑ i ∈ s.attach, c i • f i) = 0
      rw [map_sum]
      simp only [LinearMap.proj_apply,Pi.smul_apply,smul_eq_mul,hi]
      rw [Finset.sum_attach s (fun i => c i * u i x)]
      exact he x
    have hw := congrArg P hz
    simp only [map_sum,map_smul,smul_eq_mul,hp,map_zero] at hw
    rw [← Finset.sum_attach s (fun i => algebraMap K K (c i) * w i)]
    exact hw
  exact ScalarRelations.extend u w h'

end SharedLean
