import ColmezArithmetic.RankCompactRelabel
import ColmezArithmetic.RankWeightMinors
import Lib.Adelic.AutomorphicForms.Basic

/-!
# Reindexing the discrete-series test kernel

The normalized Flensted–Jensen integral, the coefficient on the
indefinite unitary group and its formal degree are unchanged. The
resulting archimedean map respects the full product of kernels.
-/

noncomputable section
open New NumberField MeasureTheory Measure Matrix
open scoped Classical

namespace Colmez.RankChain.Relabel

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (ε : ι → ℤˣ) (l : ι → ℤ)

theorem normSq :
    (toHCParam (ε ∘ e.symm) (l ∘ e.symm)).kTypeNormSq = (toHCParam ε l).kTypeNormSq := by
  have hv := compact_haar e ε
  unfold HCParam.kTypeNormSq
  rw [← hv.integral_comp (hv.measurable.measurableEmbedding (compact e ε).injective)]
  simp only [compact_apply, toHCParam, weight]

theorem jensen (g z : Matrix ι ι ℂ) :
    (toHCParam (ε ∘ e.symm) (l ∘ e.symm)).flenstedJensen
      (g.submatrix e.symm e.symm) (z.submatrix e.symm e.symm) =
      (toHCParam ε l).flenstedJensen g z := by
  have hv := compact_haar e ε
  unfold HCParam.flenstedJensen
  rw [← hv.integral_comp (hv.measurable.measurableEmbedding (compact e ε).injective),
    lowest, normSq]
  have hn : -(paramAddRho l ∘ e.symm) = (-paramAddRho l) ∘ e.symm := rfl
  simp only [toHCParam, param, hn, compact_apply, submatrix_mul_equiv,
    conjTranspose_submatrix, weight]

theorem coeff (g : Matrix ι ι ℂ) :
    (toHCParam (ε ∘ e.symm) (l ∘ e.symm)).dsCoeff (g.submatrix e.symm e.symm) =
      (toHCParam ε l).dsCoeff g := by
  unfold HCParam.dsCoeff
  rw [diag, inv_submatrix_equiv, submatrix_mul_equiv, jensen]

theorem degree :
    (toHCParam (ε ∘ e.symm) (l ∘ e.symm)).formalDegree = (toHCParam ε l).formalDegree := by
  have hv := haar e (sign e ε)
  unfold HCParam.formalDegree
  rw [← hv.integral_comp (hv.measurable.measurableEmbedding (unitary e ε).injective)]
  exact congrArg Inv.inv (integral_congr_ae (Filter.Eventually.of_forall
    fun g ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (coeff e ε l g)))

theorem kernel (g : USign ε) :
    (toHCParam (ε ∘ e.symm) (l ∘ e.symm)).dsKernel (unitary e ε g) =
      (toHCParam ε l).dsKernel g := by
  unfold HCParam.dsKernel
  rw [degree]
  exact congrArg (fun z : ℂ ↦ ((toHCParam ε l).formalDegree : ℂ) * star z) (coeff e ε l g)

variable {E : Type} [Field E] [NumberField E]

def realEquiv : USign ε ≃ᵐ USign (ε ∘ e.symm) where
  toEquiv := (unitary e ε).toEquiv
  measurable_toFun := (haar e (sign e ε)).measurable
  measurable_invFun := by
    have hm := (haar e (sign e ε)).measurable.measurableEmbedding (unitary e ε).injective
    apply hm.measurable_comp_iff.mp
    change Measurable fun x ↦ unitary e ε ((unitary e ε).symm x)
    simp only [MulEquiv.apply_symm_apply]
    exact measurable_id

def arch : GInf E ε ≃ᵐ GInf E (ε ∘ e.symm) :=
  MeasurableEquiv.piCongrRight fun _ ↦ realEquiv e ε

theorem arch_volume : MeasurePreserving (arch (E := E) e ε) :=
  volume_preserving_pi fun _ ↦ haar e (sign e ε)

theorem arch_kernel (w : InfinitePlace E → ι → ℤ) (g : GInf E ε) :
    typeKernel (fun v ↦ w v ∘ e.symm) (ε ∘ e.symm) (arch e ε g) = typeKernel w ε g :=
  Finset.prod_congr rfl fun v _ ↦ kernel e ε (w v) (g v)

end Colmez.RankChain.Relabel
