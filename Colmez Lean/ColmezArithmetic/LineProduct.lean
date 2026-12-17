import ColmezArithmetic.LineNormalization
import ColmezArithmetic.LineWeights

/-!
# Comparison with a Hecke series on the open half-plane

The Euler expansion and logarithmic derivative have different
indexing sets. The finite-prime computation reconciles them and
the real limit fixes the integration constant.
-/
noncomputable section
open NumberField New IntermediateField Filter Topology
open scoped Classical
namespace Colmez
variable {F : Type} [Field F] [NumberField F]

/-- These are the analytic properties of an entire, nonprincipal
ideal character series used by the Euler comparison. -/
def IdealSeries (ψ : Ideal (𝓞 F) →* ℂ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) ∧
    (∀ I : Ideal (𝓞 F), ‖ψ I‖ ≤ 1) ∧
    (∀ x : ℝ, 1 < x → L x = ∑' I : Ideal (𝓞 F), ψ I * (I.absNorm : ℂ) ^ (-(x : ℂ))) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesHasSum (placeWeight ψ) s (-logDeriv L s)

theorem IdealSeries.limit {ψ : Ideal (𝓞 F) →* ℂ} {L : ℂ → ℂ} (h : IdealSeries ψ L) :
    Tendsto (fun x : ℝ => L x) atTop (𝓝 1) := by
  obtain ⟨_,_,hb,he,_⟩ := h
  apply (eulerProd_limit (a := fun v : FinPlace F => ψ v.asIdeal) (fun _ => hb _)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact ((hasSum_eulerProd ψ hb hx).tsum_eq).symm.trans (he x hx).symm

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (H : Subgroup (K ≃ₐ[ℚ] K))

theorem induced_product (χ : H →* ℂ) {ψ : Ideal (𝓞 (fixedField H)) →* ℂ}
    (hv : HasLocalValues (relativeLine H χ) ψ) {L : ℂ → ℂ} (h : IdealSeries ψ L) :
    ∀ s : ℂ, 1 < s.re → L s = (arithmeticData K).artinExp (H.indClassFun χ) s := by
  refine FrobeniusData.artinExp_of_logDeriv _ _ h.1 (fun z hz => h.2.1 z hz.le) ?_ h.limit
  intro s hs
  rw [induced_eulerCoeff H χ hv, (h.2.2.2.2 s hs).LSeries_eq, neg_neg]

end Colmez
