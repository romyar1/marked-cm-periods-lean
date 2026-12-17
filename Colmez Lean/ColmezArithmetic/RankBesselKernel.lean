import ColmezArithmetic.RankPeriod

/-!
# Reproducing the Riesz representative pointwise

Expand the period in any orthonormal basis of the principal space.
The conjugate of the evaluation kernel occurs under the integral
over the Bessel quotient, with no sum outside the integral.
-/

noncomputable section
open New New.Space New.Grading NumberField MeasureTheory
open scoped Classical InnerProductSpace

namespace Colmez.RankChain
variable {E ι X I : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (hs : Odd s) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (g : G E ε)
    (a : GInf E ε → ℂ) (J : Subgroup (Gf E ι)) [Fintype I]
    (b : OrthonormalBasis I ℂ (levelSpace (V.formRep a) J))

def spectralKernel (h x : G E ε) : ℂ := ∑ i, star ((b i).val h) * (b i).val x

variable [WeilData E] [FiniteDimensional ℂ (levelSpace (V.formRep a) J)]

set_option maxHeartbeats 750000 in
theorem period_eval (φ : AlgForm X κ e) (x : G E ε) :
    (period Y hs t g a J φ).val x =
      ∫ r : Y.besselGroup, Y.sourceFn t φ r * spectralKernel a J b (r.val * g) x
        ∂Y.besselMeasure := by
  let ev : levelSpace (V.formRep a) J →ₗ[ℂ] ℂ :=
    { toFun y := y.val x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hint (i : I) : Integrable (fun r : Y.besselGroup ↦ Y.sourceFn t φ r *
      star ((b i).val (r.val * g))) Y.besselMeasure :=
    bessel_integrable Y g (W := Y.sourceFn t φ) (y := star (b i).val.val)
      (Y.isEquivariant_sourceFn hs t φ) (b i).val.2.toIsAutomorphic.conj
  calc
    _ = ∑ i, ⟪b i, period Y hs t g a J φ⟫_ℂ * (b i).val x := by
      change ev (period Y hs t g a J φ) = ∑ i, ⟪b i, period Y hs t g a J φ⟫_ℂ * ev (b i)
      simpa only [map_sum, map_smul, smul_eq_mul] using
        congrArg ev (b.sum_repr' (period Y hs t g a J φ)).symm
    _ = ∑ i, ∫ r : Y.besselGroup, Y.sourceFn t φ r * star ((b i).val (r.val * g)) *
        (b i).val x ∂Y.besselMeasure := by simp only [period_pair, integral_mul_const]
    _ = _ := by
      rw [← integral_finsetSum _ fun i _ ↦ (hint i).mul_const ((b i).val x)]
      simp only [spectralKernel, Finset.mul_sum, mul_assoc]

end Colmez.RankChain
