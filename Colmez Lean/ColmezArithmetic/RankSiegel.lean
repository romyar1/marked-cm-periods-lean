import ColmezArithmetic.RankSiegelScale
import ColmezArithmetic.RankSiegelBound

/-!
# The Siegel inequality from the exact number of classes

No relative-index estimate is lost here. Apply the sharp mass
bound to the evaluated class count, then cancel the frame scale.
-/

noncomputable section
open New New.Filling NumberField Real
open scoped Classical
namespace Colmez.RankFilling

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem scaled_siegel
    (hc : (Fintype.card S.Classes : ℝ) =
      Nat.card (S.reducedImage besselH) * (S.N ^ 𝔰.k - 1) ^ numInfPlaces E * mass E 𝔰.k)
    (he : ((𝔰.r - 𝔰.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ 𝔰.ϱ) +
      2 * (numInfPlaces E * (2 / (S.N : ℝ))) ≤ 2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2)) :
    S.scaledSiegelConst ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * 𝔰.openCellConst ^ numInfPlaces E /
        volÔ E ^ 𝔰.n *
          (S.unipotentCovolume * (S.frameScaleProd / S.defectNorm ^ S.frameScaleDefectExp) /
            Fintype.card S.BesselCoord) ^ 2 := by
  have h : (Nat.card (S.reducedImage besselH) : ℝ) * adjusted S * mass E 𝔰.r ≤
      (1 + S.b⁻¹ ^ 9) * Fintype.card S.Classes := by
    rw [mul_assoc, hc]
    exact (mul_le_mul_of_nonneg_left (adjusted_bound S he) (by positivity)).trans_eq (by ring)
  have hr := New.rootDiscr_pos E
  have hJ : 0 < √√|(NumberField.discr E : ℝ)| := by rw [root_eq]; positivity
  have hv : (0 : ℝ) < volÔ E := by rw [volÔ_eq]; positivity
  have hN := S.N_prime.pos
  have hV := 𝔰.openCellConst_pos
  rw [adjusted, pow_add (volÔ E : ℝ), mul_comm 2 (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)), pow_mul] at h
  rw [scaledSiegelConst, S.card_reducedImage_besselS, Nat.cast_mul, mainSecondMoment, sourceDim,
    Nat.cast_mul, cancel_covolume, Shape.n]
  exact scale_inequality (Nat.cast_nonneg _) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (mass_pos E 𝔰.r) S.besselDegree_pos
    (Nat.cast_pos.mpr Fintype.card_pos) h

end Colmez.RankFilling
