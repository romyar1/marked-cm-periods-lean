import ColmezArithmetic.CanonicalHeight
import ColmezArithmetic.RayGaussian
import ColmezArithmetic.GeometricTheorem

/-!
# Regularity of the complete CM type at zero

The constant part is controlled by the Riemann zeta function. For the
odd part, induction on lines and the primitive ray functional equations
give a regular continuation. Self-duality returns the original overlap.
-/
noncomputable section
open NumberField SharedLean.CM SharedLean.Artin ArithmeticFunction
open scoped Classical
namespace Colmez

theorem FrobeniusData.regular_trivial {G : Type} [Group G] [Fintype G]
    (D : FrobeniusData G) : (1 : G → ℂ) ∈ regularSpace D.eulerLog 0 := by
  have hz : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have ha := analyticOn_riemannZeta 0 (by simp)
  refine ⟨logDeriv riemannZeta, meromorphic_zeta.deriv.div meromorphic_zeta,
    ha.deriv.div ha hz, ?_⟩
  intro z h
  have he : eulerCoeff (D.coeff 1) = fun n => (vonMangoldt n : ℂ) := by
    funext n
    simp [eulerCoeff,FrobeniusData.coeff,inertiaMean,Fintype.card_ne_zero]
  change deriv riemannZeta z / riemannZeta z = -LSeries (eulerCoeff (D.coeff 1)) z
  rw [he,LSeries_vonMangoldt_eq_deriv_riemannZeta_div h,neg_div,neg_neg]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)

theorem LineTheory.regular_balanced (h : LineTheory K) {u : G → ℂ} (hc : IsClass u)
    (hb : (conjugation K).Balanced u) :
    dual u ∈ regularSpace (arithmeticData K).eulerLog 0 := by
  obtain ⟨k,hk⟩ := hb
  let v := u - (k / 2) • (1 : G → ℂ)
  have hv : IsClass v := by
    intro s g
    simp only [v,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,hc s g]
  have ho (x : G) : v ((conjugation K).val * x) = -v x := by
    simp only [v,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    linear_combination hk x
  have hr := (h.reflect hv ho).2.1
  have he : dual v + (k / 2) • (1 : G → ℂ) = dual u := by
    rw [show v = _ from rfl, map_sub, map_smul, show dual (1 : G → ℂ) = 1 from rfl,
      sub_add_cancel]
  rw [← he]
  exact Submodule.add_mem _ hr (Submodule.smul_mem _ _ (arithmeticData K).regular_trivial)

theorem cm_lineTheory (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K] :
    LineTheory K := by
  refine (heckeLines_of_abelian (K := K) ?_).toTheta.toTheory
  intro x
  have := lineField_real x
  exact abelian_theta_of_gaussian x (Ray.gaussian (lineField x))

theorem regular_split_total {E : Type} [Field E] [NumberField E]
    (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    total (splitType ι Φ) ∈ regularSpace (arithmeticData K).eulerLog 0 := by
  have h := (cm_lineTheory K).regular_balanced (total_class _) (split_total_balanced ι Φ)
  rwa [dual_total] at h

end Colmez
