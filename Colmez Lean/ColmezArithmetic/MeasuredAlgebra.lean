import ColmezArithmetic.MeasuredModels

/-!
# Products and separating axes of the integral order

Evaluation at each embedding preserves multiplication. A nonzero
coordinate vector supported on one label can be chosen in the
integral order, even at primes where the order is not a product.
-/
noncomputable section
open NumberField Module New.Colmez TensorProduct
open scoped Classical TensorProduct
namespace Colmez.Measured

variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] (φ : K →ₐ[ℚ] L)

theorem tensorValues_tmul (z : 𝓞 L) (a : 𝓞 E) (ρ : E →ₐ[ℚ] K) :
    tensorValues E φ (z ⊗ₜ[ℤ] a) ρ = z * integralLabel (φ.comp ρ) a := by
  have hz : z ⊗ₜ[ℤ] a = z • ((1 : 𝓞 L) ⊗ₜ[ℤ] a) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [hz,map_smul,tensorValues_one]
  rfl

theorem tensorValues_mul (r t : DeRhamFiber E (𝓞 L)) (ρ : E →ₐ[ℚ] K) :
    tensorValues E φ (r * t) ρ = tensorValues E φ r ρ * tensorValues E φ t ρ := by
  induction r using TensorProduct.inductionOn with
  | add a b ha hb => rw [add_mul,map_add,Pi.add_apply,ha,hb,map_add,Pi.add_apply,add_mul]
  | tmul z a =>
    induction t using TensorProduct.inductionOn with
    | add b c hb hc => rw [mul_add,map_add,Pi.add_apply,hb,hc,map_add,Pi.add_apply,mul_add]
    | tmul w b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,tensorValues_tmul,tensorValues_tmul,
        tensorValues_tmul,map_mul,mul_mul_mul_comm]

theorem separating_tensor [IsGalois ℚ K] (ρ : E →ₐ[ℚ] K) :
    ∃ r : DeRhamFiber E (𝓞 L), tensorValues E φ r ρ ≠ 0 ∧
      ∀ ψ, ψ ≠ ρ → tensorValues E φ r ψ = 0 := by
  obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (full_ne_zero φ ρ)
  have hs := (order_axis φ ρ a).mpr ha
  obtain ⟨r,hr⟩ := (tensorValues_range φ).ge hs
  exact ⟨r,by rwa [hr,Pi.single_eq_same],fun ψ hψ => by rw [hr,Pi.single_eq_of_ne hψ]⟩

end Colmez.Measured
