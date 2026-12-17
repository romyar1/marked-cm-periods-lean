import ColmezArithmetic.RectMean

/-!
# The exact difference in the quadratic mean formula

The Artin side of the quadratic mean is evaluated by summing the total
class functions of the CM types. Its constant character contributes
exactly the difference between the two metrics on the Hodge line.
-/
noncomputable section
open NumberField SharedLean.CM Module Finset
open scoped Classical Real
namespace Colmez
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

def quadraticMeanValue : ℝ :=
  -(1 / 2 : ℝ) * (deriv (quadraticL K) 0 / quadraticL K 0).re -
    (1 / 4 : ℝ) * quadraticLogDiscr K

def MeanUpperBound : Prop :=
  (∑ S : EmbeddingType K, typeHeight S) / 2 ^ finrank ℚ (maximalRealSubfield K) ≤
    quadraticMeanValue K

set_option maxHeartbeats 1800000 in
theorem sum_height_gap :
    (∑ S : EmbeddingType K, ((stableFaltingsHeight S : ℂ) - canonicalArtinHeight S)) =
      (((∑ S : EmbeddingType K, typeHeight S) -
        quadraticMeanValue K * 2 ^ finrank ℚ (maximalRealSubfield K) : ℝ) : ℂ) := by
  let η : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hq := quadratic_value K (quadraticL_series K) (quadraticL_ne_zero K)
  rw [inducedQuadratic_character] at hq
  have hdeg : (finrank ℚ K : ℂ) = 2 * genus (K ≃ₐ[ℚ] K) := by
    rw [genus,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    ring
  rw [sum_sub_distrib,
      ← (typeEquiv K η).symm.sum_comp (fun S => (stableFaltingsHeight S : ℂ)),
      ← (typeEquiv K η).symm.sum_comp canonicalArtinHeight,
      ← (typeEquiv K η).symm.sum_comp typeHeight]
  simp only [stableFaltingsHeight,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_ofNat,← artinHeightAt_eq_canonical (AlgHom.id ℚ K) η,
    artinHeightAt,split_total,Equiv.apply_symm_apply,sum_sub_distrib,sum_neg_distrib,
    ← sum_div,← map_sum,sum_total,map_add,map_smul,smul_eq_mul,conductor_one,
    artinZ_trivial,trivial_log_derivative,sum_const,card_univ,nsmul_eq_mul]
  rw [hdeg,card_galois_types,hq,quadratic_conductor,quadraticMeanValue]
  push_cast
  ring

theorem meanFormula_iff_sumHeightFormula : MeanFormula K ↔ SumHeightFormula K := by
  have hn : (2 ^ finrank ℚ (maximalRealSubfield K) : ℝ) ≠ 0 := by positivity
  rw [SumHeightFormula, ← sub_eq_zero, ← sum_sub_distrib, sum_height_gap,
      Complex.ofReal_eq_zero, sub_eq_zero, MeanFormula, div_eq_iff hn]
  rfl

end Colmez
