import ColmezArithmetic.RankFillingBlocks
import New.Spanning.Unfolding.AmplitudeSums

/-!
# Integrability of the cut-off Bessel coordinates

The absolute integral is bounded using the unipotent quotient measure
and the product of the local L¹ norms. The exchange of summation and
integration uses the absolutely summable majorant from Axiom Math.

The coordinate and exchange arguments adapt Axiom Math,
`New/Spanning/Unfolding/PoincareSeries.lean`, lines 290–299 and 777–789,
and `New/Spanning/RemainingTerms/SchurTest.lean`, lines 198–223,
revision c578e9b1 under Apache 2.0. See `third_party/erh-totally-real`.
-/

noncomputable section
open New New.Filling NumberField MeasureTheory Measure Complex Subgroup Finset PiLp
open scoped Classical ENNReal

namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

def factor (p : S.Classes × S.BesselCoord) (y : InfinitePlace E → 𝔰.G₁) : ℂ :=
  (S.classCutoff p.1 y).toReal • S.besselFn .full y p.2

variable [LocallyUnramifiedCM E]

omit [LocallyUnramifiedCM E] in
private theorem size_bound (p : S.Classes × S.BesselCoord) (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselFn .full y p.2‖ₑ ≤ ∏ v, ‖(S.besselSystem v).besselFn .full (y v)‖ₑ := by
  simp only [besselFn, eNorm_eq_nnNorm, nnNorm_prod]
  norm_cast
  gcongr
  exact nnNorm_apply_le _ _

set_option maxHeartbeats 400000 in
private theorem prod_bound [S.IsAdmissible] (c : S.Classes) :
    (∫⁻ y : InfinitePlace E → 𝔰.G₁, S.classCutoff c y *
       ∏ v, ‖(S.besselSystem v).besselFn .full (y v)‖ₑ) < ⊤ := by
  let w := fun (v : InfinitePlace E) (y : 𝔰.G₁) ↦ ‖(S.besselSystem v).besselFn .full y‖ₑ
  have h_inv (v : InfinitePlace E) (u : 𝔰.G₁) (hu : u ∈ besselU) (y : 𝔰.G₁) :
      w v (u * y) = w v y := by
    obtain ⟨_,h⟩ := (S.besselSystem v).isCutPair.isBesselFunction .full
    simp [w, ← ofReal_norm, norm_smul, h, hu]
  have h_local (v : InfinitePlace E) : (∫⁻ y, w v y ∂besselQuotMeasure) < ⊤ :=
    (S.besselSystem v).isCutPair.integrable.hasFiniteIntegral
  refine (lintegral_classCutoff_mul_prod (w := w) (fun _ ↦ by unfold w; fun_prop)
    h_inv c).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top fun v _ ↦ h_local v)

set_option maxHeartbeats 350000 in
theorem factor_integrable [S.IsAdmissible] (p : S.Classes × S.BesselCoord) :
    Integrable (factor p) := by
  have hmeas : Measurable (factor p) := by unfold factor; fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun y ↦ ?_).trans_lt (prod_bound p.1)
  unfold factor
  refine (enorm_toReal_smul_le _ _).trans ?_
  exact mul_le_mul_right (size_bound p y) _

theorem amplitude_integral {S : Filling E 𝔰} [S.IsAdmissible] (T : Set (S.G E))
    (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) (i : S.BesselCoord × S.BesselCoord) :
    S.amplitudeSum .full T c s c' i =
      ∫ y : NumberField.InfinitePlace E → 𝔰.G₁, ∑' γ : ↥(T ∩ S.termsOver c s c'),
        (S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal •
          S.besselKernel .full γ y i := by
  have h_fin : ∑' γ : ↥(T ∩ S.termsOver c s c'), ∫⁻ y,
      ‖(S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal •
        S.besselKernel .full γ y‖ₑ < ⊤ := by
    grw [enorm_toReal_smul_le]
    exact (le_tsum _ c').trans_lt (tsum_amplitudeMajorant_lt_top T c s)
  simpa only [amplitudeSum, amplitude, PiLp.smul_apply] using
    tsum_integral_apply (by fun_prop) h_fin i

end Colmez.RankFilling
