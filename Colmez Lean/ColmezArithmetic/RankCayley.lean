import Lib.Adelic.Unitary.RationalPoints
import Lib.DiscreteSeries.Haar.CayleyChart

/-!
# Reindexing preserves the normalized unitary measure

The two Cayley charts have the same determinant density after the
coordinate permutation on the real matrix space. This accounts for the
normalization in the indefinite case, where Haar uniqueness alone would
leave an unspecified constant.
-/

noncomputable section
open New MeasureTheory Measure Matrix
open scoped Classical

namespace Colmez.RankChain.Relabel
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') {J : Matrix ι ι ℂ} {J' : Matrix ι' ι' ℂ}
    (h : J.submatrix e.symm e.symm = J')

omit [DecidableEq ι] [DecidableEq ι'] in
theorem matrix_volume : MeasurePreserving
    (Matrix.reindex e e : Matrix ι ι ℝ → Matrix ι' ι' ℝ) :=
  volume_preserving_arrowCongr' e (MeasurableEquiv.arrowCongr' e (.refl ℝ))
    (volume_preserving_arrowCongr' e _ (MeasurePreserving.id _))

omit [Fintype ι] [Fintype ι'] in
theorem skew (y : Matrix ι ι ℝ) :
    skewOfReal (y.submatrix e.symm e.symm) = (skewOfReal y).submatrix e.symm e.symm := by
  refine Matrix.ext fun i j ↦ ?_
  simp [skewOfReal]

include h

theorem denom (y : Matrix ι ι ℝ) :
    cayleyDenom J' (y.submatrix e.symm e.symm) =
      (cayleyDenom J y).submatrix e.symm e.symm := by
  subst J'
  simp [cayleyDenom, skew]
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.one_apply]

theorem density (y : Matrix ι ι ℝ) :
    cayleyDensity J' (y.submatrix e.symm e.symm) = cayleyDensity J y := by
  rw [cayleyDensity, denom e h, ← h, det_submatrix_equiv_self, det_submatrix_equiv_self,
    ← Fintype.card_congr e]

variable [IsHermitianInvolution J] [IsHermitianInvolution J']

theorem chart (y : Matrix ι ι ℝ) :
    cayleyChart J' (y.submatrix e.symm e.symm) = U.reindex e h (cayleyChart J y) := by
  apply Subtype.ext
  apply Units.ext
  change (cayleyChart J' _).val.val = (cayleyChart J y).val.val.submatrix e.symm e.symm
  change (2 : ℂ) • (cayleyDenom J' (y.submatrix e.symm e.symm))⁻¹ - 1 =
    ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1).submatrix e.symm e.symm
  rw [denom e h, inv_submatrix_equiv]
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.one_apply]

omit [IsHermitianInvolution J] in
theorem continuous : Continuous (U.reindex e h) := by
  rw [continuous_U_iff_matrix]
  change Continuous fun x : U J ↦ x.val.val.submatrix e.symm e.symm
  fun_prop

theorem haar : MeasurePreserving (U.reindex e h) := by
  refine ⟨(continuous e h).measurable, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hv := matrix_volume e
  rw [lintegral_map hf (continuous e h).measurable, lintegral_eq_cayleyChart,
    lintegral_eq_cayleyChart, ← hv.setLIntegral_comp_preimage_emb
      (hv.measurable.measurableEmbedding (Matrix.reindex e e).injective)]
  simp only [Set.preimage_ofPred_eq, reindex_apply, denom e h, det_submatrix_equiv_self,
    density e h, chart e h, Fintype.card_congr e]

end Colmez.RankChain.Relabel
