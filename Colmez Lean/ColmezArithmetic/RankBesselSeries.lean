import ColmezArithmetic.RankBesselKernel
import Lib.Adelic.TraceFormula.OrbitalUnfolding

/-!
# The rational kernel series realizes the Bessel period

The sum is over the rational unitary group. Its absolute convergence
follows from the decay estimate for the type kernel. The spectral
expansion identifies its integral over the Bessel quotient pointwise
with the Riesz representative, multiplied by the volume of the level.
-/

noncomputable section
open New New.Space New.Grading NumberField MeasureTheory Fintype
open scoped Classical InnerProductSpace

namespace Colmez.RankChain
variable {E ι X I : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (hs : Odd s) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (g : G E ε)
    (a : GInf E ε → ℂ) (J : Subgroup (Gf E ι))

def rationalTerm (V : Space E ι ε) (h x : G E ε) (γ : V.Γ) : ℂ :=
  a (h⁻¹ * γ.val * x).1 * (J : Set (Gf E ι)).indicator 1 (h⁻¹ * γ.val * x).2

def rationalKernel (V : Space E ι ε) (h x : G E ε) : ℂ :=
  star (∑' γ : V.Γ, rationalTerm a J V h x γ)

variable [Nonempty ι] [hJ : IsLevel J] (ha : IsCuspKernel (13 * card ι ^ 3) a)

include ha in
theorem rationalTerm_summable (V : Space E ι ε) (h x : G E ε) :
    Summable (rationalTerm a J V h x) := by
  let i : U V.J ≃ V.Γ := (MonoidHom.ofInjective V.ratEmbed_injective).toEquiv
  have hi (γ : U V.J) : (i γ : G E ε) = V.ratEmbed γ := rfl
  rw [← i.summable_iff]
  simpa [Function.comp_def, rationalTerm, hi, kernelTerm, TestFunction.indicator] using
    V.summable_kernelTerm le_rfl (TestFunction.indicator hJ.isOpen hJ.isCompact) ha.decay .univ h x

include ha in
theorem rationalKernel_eq_sum [Fintype I] (b : OrthonormalBasis I ℂ (levelSpace (V.formRep a) J))
    (h x : G E ε) :
    rationalKernel a J V h x =
      (volume.real (J : Set (Gf E ι)) : ℂ) * spectralKernel a J b h x := by
  unfold rationalKernel rationalTerm
  rw [V.tsum_kernel_eq_sum le_rfl ha b h x]
  simp [spectralKernel, star_sum, mul_comm]

variable [WeilData E]

def besselSeries (φ : AlgForm X κ e) (x : G E ε) : ℂ :=
  ∫ r : Y.besselGroup, Y.sourceFn t φ r * rationalKernel a J V (r.val * g) x ∂Y.besselMeasure

include ha in
set_option maxHeartbeats 750000 in
theorem besselSeries_eq [FiniteDimensional ℂ (levelSpace (V.formRep a) J)]
    (φ : AlgForm X κ e) (x : G E ε) :
    besselSeries Y t g a J φ x =
      (volume.real (J : Set (Gf E ι)) : ℂ) * (period Y hs t g a J φ).val x := by
  let b := stdOrthonormalBasis ℂ (levelSpace (V.formRep a) J)
  rw [period_eval Y hs t g a J b φ x, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun r ↦ by
    dsimp only
    rw [rationalKernel_eq_sum a J ha b, mul_left_comm])

end Colmez.RankChain
