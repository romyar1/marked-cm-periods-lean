import ColmezArithmetic.AbsoluteCoefficients

/-! # The analytic value on the inverse class function in a larger normal field -/
noncomputable section
open NumberField SharedLean.CM SharedLean.Artin New.Colmez New ArithmeticFunction
open scoped Classical Real
namespace Colmez
variable {K L : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    [Field L] [NumberField L] [IsGalois ℚ L]
local notation "G" => (K ≃ₐ[ℚ] K)

theorem inverse_balanced {H : Type} [Group H] {c : Conjugation H}
    {u : H → ℂ} (hc : IsClass u) (hb : c.Balanced u) :
    IsClass (dual u) ∧ c.Balanced (dual u) := by
  obtain ⟨k,hk⟩ := hb
  refine ⟨?_,k,?_⟩
  · intro s g
    change u ((s * g * s⁻¹)⁻¹) = u (g⁻¹)
    rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,hc]
  · intro g
    change u (g⁻¹) + u ((c.val * g)⁻¹) = k
    have he : c.val⁻¹ = c.val := inv_eq_of_mul_eq_one_right c.sq
    rw [mul_inv_rev,he,c.central,hk]

omit [IsCMField K] [IsGalois ℚ L] in
theorem pullAlong_dual (φ : K →ₐ[ℚ] L) (u : G → ℂ) :
    dual (pullAlong φ u) = pullAlong φ (dual u) := by
  funext g
  change u (restrictAlong φ (g⁻¹)) = u ((restrictAlong φ g)⁻¹)
  rw [map_inv]

theorem artinZ_balanced_inflation (φ : K →ₐ[ℚ] L)
    {u : G → ℂ} (hc : IsClass u) (hb : (conjugation K).Balanced u) :
    artinZ L 0 (dual (pullAlong φ u)) = artinZ K 0 (dual u) := by
  obtain ⟨f,hf⟩ := (cm_lineTheory K).regular_balanced hc hb
  obtain ⟨hd,he⟩ := inverse_balanced hc hb
  rw [pullAlong_dual]
  have hg : Regular (arithmeticData L).eulerLog 0 (pullAlong φ (dual u)) f := by
    refine ⟨hf.meromorphic,hf.analytic,fun z hz => ?_⟩
    rw [hf.agrees z hz]
    change -LSeries (eulerCoeff ((arithmeticData K).coeff (dual u))) z =
      -LSeries (eulerCoeff ((arithmeticData L).coeff (pullAlong φ (dual u)))) z
    rw [eulerCoeff_balanced_inflation φ hd he]
  exact hg.value.trans hf.value.symm

end Colmez
