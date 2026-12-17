import ColmezArithmetic.ShortGauges
import Lib.General.Algebra.CountableOrbitDescent

/-!
# Algebraicity of each coordinate of a short form

A uniformly bounded orbit under field automorphisms of the complex
numbers consists of algebraic numbers. Apply this to the coordinates
after the integral tensor embedding and then use its left inverse.
-/
noncomputable section
open New NumberField Matrix Finset
open scoped Classical Matrix
namespace Colmez.Short

theorem algebraic_of_bounded {z : ℂ} {B : ℝ} (h : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ B) :
    IsAlgebraic ℚ z := by
  by_contra hz
  obtain ⟨m, hm⟩ := exists_nat_gt (B + ‖z‖)
  have ht : Transcendental ℚ (z + m) := by
    intro ha
    apply hz
    rw [← mem_algebraicClosure_iff] at ha ⊢
    simpa using (algebraicClosure ℚ ℂ).sub_mem ha ((algebraicClosure ℚ ℂ).natCast_mem m)
  obtain ⟨σ, he⟩ := CountableOrbit.exists_algEquiv_apply_eq hz ht
  have hu : ‖σ z‖ ≤ B := h σ.toRingEquiv
  rw [he] at hu
  have hl := norm_sub_le (z + m) z
  rw [add_sub_cancel_left, Complex.norm_natCast] at hl
  linarith

variable {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {κ : I → ℕ → ℕ} {v : WeylIndex n κ → ℂ} {B : ℝ}

theorem algebraic_tensor (h : ∀ σ : ℂ ≃+* ℂ, weylNormSq (σ ∘ v) ≤ B)
    (i : ColumnFilling (fun _ : I => n) κ) :
    IsAlgebraic ℚ ((fillingMatrixOver ℂ (fun _ : I => n) κ *ᵥ v) i) := by
  apply algebraic_of_bounded (B := Real.sqrt B)
  intro σ
  have hv := h σ
  rw [← Arch.tensor_norm_sq, EuclideanSpace.norm_sq_eq] at hv
  have ht := (single_le_sum (f := fun j => ‖Arch.tensorMap n κ (σ ∘ v) j‖ ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans hv
  apply (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans ht)).mpr
  change ‖(fillingMatrixOver ℂ (fun _ : I => n) κ *ᵥ (σ ∘ v)) i‖ ^ 2 ≤ B at ht
  simpa [mulVec, dotProduct, fillingMatrixOver] using ht

theorem algebraic_weyl (h : ∀ σ : ℂ ≃+* ℂ, weylNormSq (σ ∘ v) ≤ B)
    (j : WeylIndex n κ) : IsAlgebraic ℚ (v j) := by
  obtain ⟨Q, hQ⟩ := exists_fillingMatrix_leftInverse (n := fun _ : I => n) (κ := κ)
  have he : Q.map (Int.cast : ℤ → ℂ) * fillingMatrixOver ℂ (fun _ : I => n) κ = 1 := by
    change Q.map ⇑(Int.castRingHom ℂ) * (fillingMatrix _ κ).map ⇑(Int.castRingHom ℂ) = _
    rw [← Matrix.map_mul, hQ, Matrix.map_one] <;> simp
  have he' : Q.map (Int.cast : ℤ → ℂ) *ᵥ
      (fillingMatrixOver ℂ (fun _ : I => n) κ *ᵥ v) = v := by rw [mulVec_mulVec, he, one_mulVec]
  rw [← mem_algebraicClosure_iff, ← he', mulVec, dotProduct]
  exact sum_mem fun i _ => (algebraicClosure ℚ ℂ).mul_mem
    ((algebraicClosure ℚ ℂ).intCast_mem _) (mem_algebraicClosure_iff.mpr (algebraic_tensor h i))

theorem IsShort.algebraic {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {φ : AlgForm n κ e}
    (h : IsShort B φ) (g : Gf E n) (j : WeylIndex n κ) :
    IsAlgebraic ℚ (φ.val g j) := algebraic_weyl (fun σ => h.2 σ g) j

end Colmez.Short
