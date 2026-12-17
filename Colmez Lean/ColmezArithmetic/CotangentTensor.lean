import ColmezArithmetic.IntegralDegree
import ColmezArithmetic.QuotientDegree

/-!
# The Hermitian tensor of the two integral quotient lines

At an embedding, the metric of a section is the norm of its coordinate
divided by the product of the two tangent lengths. Equivalently, it is
given by the trace-dual Betti periods divided by the Tate norm. The
finite term is the order of the actual quotient by the section.
-/
noncomputable section
open NumberField SharedLean SharedLean.CM Module
open scoped Classical Real TensorProduct ComplexOrder
namespace Colmez.CMModel
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S) (i : Fin A.n)

abbrev cotangentTensor := Measured.W A.frame i ⊗[𝓞 A.L] Measured.W A.transpose_frame i

def tensorCoordinate : A.cotangentTensor i ≃ₗ[𝓞 A.L] 𝓞 A.L :=
  TensorLine.product (A.firstQuotient i) (A.secondQuotient i)

theorem tensorCoordinate_tmul (u : Measured.W A.frame i) (v : Measured.W A.transpose_frame i) :
    A.tensorCoordinate i (u ⊗ₜ[𝓞 A.L] v) = A.firstQuotient i u * A.secondQuotient i v :=
  TensorLine.product_tmul _ _ _ _

theorem nonzero_tensor : ∃ v : A.cotangentTensor i, v ≠ 0 :=
  ⟨(A.tensorCoordinate i).symm 1,
    (map_ne_zero_iff _ (A.tensorCoordinate i).symm.injective).mpr one_ne_zero⟩

def tensorMetric (σ : A.L →+* ℂ) (v : A.cotangentTensor i) : ℝ :=
  ‖σ (A.tensorCoordinate i v : A.L)‖ / (‖A.C.t σ i‖ * ‖A.D.t σ i‖)

theorem tensorMetric_betti (b : A.Betti) (σ : A.L →+* ℂ) (v : A.cotangentTensor i) :
    A.tensorMetric i σ v =
      ‖σ (A.tensorCoordinate i v : A.L)‖ * (‖b.w σ i‖ * ‖b.z σ i‖) / (2 * π) := by
  have ht : 2 * π ≠ 0 := by positivity
  have hw := left_ne_zero_of_mul ((b.product σ i).symm ▸ ht :
    ‖b.w σ i‖ * ‖b.z σ i‖ * (‖A.C.t σ i‖ * ‖A.D.t σ i‖) ≠ 0)
  rw [tensorMetric, ← b.product σ i, mul_comm (‖b.w σ i‖ * ‖b.z σ i‖),
    mul_div_mul_right _ _ hw]

theorem tensor_degree (v : A.cotangentTensor i) (hv : v ≠ 0) :
    integralDegree (A.tensorMetric i) v = 2 * A.C.part A.D i := by
  have hn : (finrank ℚ A.L : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := A.L)).ne'
  have hc (σ) := norm_ne_zero_iff.mpr (A.C.regular σ i)
  have hd (σ) := norm_ne_zero_iff.mpr (A.D.regular σ i)
  rw [integralDegree_eq (A.tensorCoordinate i) (A.tensorMetric i) (fun σ => ‖A.C.t σ i‖ * ‖A.D.t σ i‖)
    (fun σ => mul_ne_zero (hc σ) (hd σ)) (fun _ _ => rfl) v hv]
  simp only [Real.log_mul (hc _) (hd _), HodgeChart.part, New.Arakelov.hodgeMarkedHeight]
  field_simp

theorem tensor_degree_eq (ha : A.Compatible) (v : A.cotangentTensor i) (hv : v ≠ 0) :
    integralDegree (A.tensorMetric i) v = 2 * componentHeight S (η.comp (A.τ i)) := by
  rw [A.tensor_degree i v hv, componentHeight_eq A ha i]

theorem tensor_lower_bound [IsCMField K] (ha : A.Compatible) (v : A.cotangentTensor i) (hv : v ≠ 0) :
    (Real.log (rootDiscr E / (2 * π)) : ℂ) - Real.eulerMascheroniConstant +
      artinZ K 1 (oddPart (marked (splitType η S) (A.τ i))) ≤
        (integralDegree (A.tensorMetric i) v : ℂ) := by
  rw [A.tensor_degree i v hv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact sign_at_model A ha i

end Colmez.CMModel
