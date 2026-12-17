import ColmezArithmetic.MeasuredAlgebra
import ColmezArithmetic.MeasuredChange

/-!
# Orthogonality of the two cotangent images

For a mark on the first chart, multiply by an integral tensor
supported there. This annihilates the second local orbit. The CM
equivariance of the change of frame forces the corresponding entry
of the second cotangent image to vanish.
-/
noncomputable section
open NumberField Module New.Colmez TensorProduct
open scoped Classical TensorProduct
namespace Colmez.Measured

variable {E K L ι κ : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [DecidableEq ι] [DecidableEq κ]
    {M : Submodule (𝓞 L) (ι → L)} {N : Submodule (𝓞 L) (κ → L)} {P : Ideal (𝓞 L)}
    (τ : ι → E →ₐ[ℚ] K) (σ : κ → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L) (ρ₀ : E →ₐ[ℚ] K)
    (F : LocalFrame (fun j => φ.comp (τ j)) M P) (G : LocalFrame (fun j => φ.comp (σ j)) N P)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M)
    (hN : CyclicFrame (fun j => φ.comp (σ j)) N)
    (C : LocalChange E L P)

theorem orbit_zero {r : DeRhamFiber E (𝓞 L)} (h : ∀ i, tensorValues E φ r (τ i) = 0) :
    tensorOrbit τ φ ρ₀ F hM r = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  change (tensorValues E φ r (τ i) : L) * F.m i = (0 : L)
  rw [h]
  exact zero_mul _

theorem cotangent_support (ξ : Dual (𝓞 L) M) (ρ : E →ₐ[ℚ] K) (h : ∀ i, τ i ≠ ρ) :
    tensorValues E φ (C.T (ξ ∘ₗ tensorOrbit τ φ ρ₀ F hM)) ρ = 0 := by
  let q := tensorOrbit τ φ ρ₀ F hM
  obtain ⟨r,hr,hz⟩ := separating_tensor φ ρ
  have he : (ξ ∘ₗ q) ∘ₗ LinearMap.mulLeft (𝓞 L) r = 0 := by
    apply LinearMap.ext
    intro x
    change ξ (q (r * x)) = 0
    have hq : q (r * x) = 0 := orbit_zero τ φ ρ₀ F hM fun i => by
      rw [tensorValues_mul,hz _ (h i),zero_mul]
    rw [hq,map_zero]
  have hu := C.mul_action r (ξ ∘ₗ q)
  rw [he,map_zero] at hu
  have hm := tensorValues_mul φ r (C.T (ξ ∘ₗ q)) ρ
  rw [← hu,map_zero,Pi.zero_apply] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left hr

theorem local_orthogonal (h : ∀ i j, σ j ≠ τ i)
    (ξ : Dual (𝓞 L) M) (η : Dual (𝓞 L) N) :
    (ξ ∘ₗ tensorOrbit τ φ ρ₀ F hM) (C.T (η ∘ₗ tensorOrbit σ φ ρ₀ G hN)) = 0 := by
  rw [LinearMap.comp_apply,orbit_zero τ φ ρ₀ F hM
    (fun i => cotangent_support σ φ ρ₀ G hN C η (τ i) (h i)),map_zero]

end Colmez.Measured
