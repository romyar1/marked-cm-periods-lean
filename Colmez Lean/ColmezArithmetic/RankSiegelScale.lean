import ColmezArithmetic.RankSiegelCell

/-!
# Removing the frame scale and the different defect

The unipotent covolume cancels both factors. The remaining
inequality is the sharp mass bound multiplied by a single
nonnegative scalar. The covolume calculation follows Axiom Math,
`New/Spanning/Unfolding/FillingAdmissible.lean`, lines 1214–1231,
revision c578e9b1, under Apache 2.0. See `third_party/erh-totally-real`.
-/
noncomputable section
open New New.Filling NumberField Real Finset
open scoped Classical
namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem cancel_covolume :
    S.unipotentCovolume * (S.frameScaleProd / S.defectNorm ^ S.frameScaleDefectExp) =
      (S.unipotentOrder : ℝ) / ((S.N : ℝ) ^ 𝔰.k) ^ numInfPlaces E /
        volÔ E ^ (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)) * √√|(NumberField.discr E : ℝ)| ^ 𝔰.ϱ := by
  have hd : ∑ a ∈ range 𝔰.ϱ, (a + (𝔰.k + 1) + a) = 𝔰.ϱ * (𝔰.ϱ + 𝔰.k) := by
    induction 𝔰.ϱ with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  have he : 2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)) + 𝔰.ϱ = 𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1) := by ring
  rw [unipotentCovolume, hd, he, unipotentOrder, div_pow, ← pow_mul,
    mul_comm (𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)) (numInfPlaces E), Nat.cast_pow]
  have hd' := S.defectNorm_pos
  have hf := S.frameScaleProd_pos
  field_simp

theorem scale_inequality {H U C c n v w V J G D t r : ℝ}
    (hC : 0 ≤ C) (hn : 0 < n) (hv : 0 < v) (hw : 0 < w) (hV : 0 < V) (hJ : 0 < J)
    (hG : 0 < G) (hD : 0 < D) (ht : 0 < t)
    (h : H * (c * n^2 * (v * w^2) / (V * J^2)) * G ≤ r * C) :
    H * U * U * C * c ≤
      r * ((C*t)^2 / (D*G)) * D * V / v * (U / n / w * J / t)^2 := by
  let A := U^2 * C * V * J^2 / (G * n^2 * v * w^2)
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ = (H * (c * n^2 * (v * w^2) / (V * J^2)) * G) * A := by
      unfold A
      field_simp
    _ ≤ r * C * A := mul_le_mul_of_nonneg_right h ha
    _ = _ := by
      unfold A
      field_simp

end Colmez.RankFilling
