import ColmezArithmetic.MeasuredScalars
import ColmezArithmetic.MeasuredNorm

/-!
# A period formula with the actual fractional denominators

Arbitrary field elements are tested, so the two ideals describe
all multipliers that make the rescaled differential and the reciprocal
class integral. Their valuations use the negative normalized logarithms
of the absolute fractional norms.
-/
noncomputable section
open NumberField Module New.Colmez SharedLean.CM
open scoped Classical nonZeroDivisors
namespace Colmez
namespace Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)}
    (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG)

include hfg in
theorem differential_rescaled (i : ι) (x : Lˣ) (z : L) :
    z ∈ rescaled x (cotangentIdeal τ φ M hM i) ↔
      ∀ P : Ideal (𝓞 L), P.IsMaximal → ∀ F : LocalFrame (fun j => φ.comp (τ j)) M P,
        ∃ s : 𝓞 L, s ∉ P ∧ ∃ ξ : Dual (𝓞 L) (DeRhamFiber E (𝓞 L)), ∀ r, (ξ r : L) =
          (s : L) * (z * ((x : L) * (tensorOrbit τ φ (τ i) F hM r).val i)) := by
  rw [cotangentIdeal_eq,mem_rescaled,dual_fractional τ φ hM hfg]
  simp only [dualIntegralAt_tensor,LinearMap.smul_apply,smul_eq_mul,mul_assoc,tensorOrbit_apply]

include hM hfg in
theorem reciprocal_rescaled [Fintype ι] (hτ : Function.Injective τ) (i : ι) (y : Lˣ) (z : L) :
    z ∈ rescaled y⁻¹ (reciprocalIdeal τ φ M i) ↔
      ∀ P : Ideal (𝓞 L), P.IsMaximal → ∀ F : LocalFrame (fun j => φ.comp (τ j)) M P,
        ∃ s : 𝓞 L, s ∉ P ∧ ∃ r : DeRhamFiber E (𝓞 L), ∀ ρ,
          (tensorValues E φ r ρ : L) = (s : L) * (z * ((y : L)⁻¹ * opposite τ F.m i ρ)) := by
  rw [reciprocalIdeal_eq,mem_rescaled,opposite_fractional τ φ hM hfg hτ]
  simp only [integralAt_tensor,Pi.smul_apply,smul_eq_mul,Units.val_inv_eq_inv_val,mul_assoc]

end Measured

open Measured
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S)

theorem CMModel.Betti.fractional_formula (b : A.Betti) (i : Fin A.n) (x y : A.Lˣ) :
    b.measured i x y =
      (b.ratio i x y - (valuation (rescaled x (cotangentIdeal A.τ A.φ A.C.lattice A.frame i)) -
        valuation (rescaled y⁻¹ (reciprocalIdeal A.transposeLabels A.φ A.D.lattice i)))) / 2 := by
  have hc := full_ne_zero A.φ (A.τ i)
  have hd := full_ne_zero A.φ (A.transposeLabels i)
  rw [← tensor_denominators A.τ A.φ _ A.distinct A.frame A.C.fg] at hc
  rw [← tensor_denominators A.transposeLabels A.φ _ (dualLabel_involution.injective.comp A.distinct)
    A.transpose_frame A.D.fg] at hd
  rw [valuation_rescaled x (left_ne_zero_of_mul hc),
    valuation_rescaled y⁻¹ (right_ne_zero_of_mul hd),elementLog_inv,
    cotangentIdeal_eq,reciprocalIdeal_eq,b.lattice_formula A]

theorem markedPeriod_eq_fractional (ha : A.Compatible) (b : A.Betti) (i : Fin A.n) (x y : A.Lˣ) :
    markedPeriod S (η.comp (A.τ i)) =
      (((b.ratio i x y - (valuation (rescaled x (cotangentIdeal A.τ A.φ A.C.lattice A.frame i)) -
        valuation (rescaled y⁻¹ (reciprocalIdeal A.transposeLabels A.φ A.D.lattice i)))) / 2 : ℝ) : ℂ) := by
  rw [markedPeriod_eq_measured A ha b i x y,b.fractional_formula A]

end Colmez
