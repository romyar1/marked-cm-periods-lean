import ColmezArithmetic.SumHeight
import ColmezArithmetic.ChartTheorem

/-!
# From the Galois quadratic mean to the sum of stable heights

Reindex the embedding types by group CM types. Their total class
functions sum to a linear combination of the constant and induced
quadratic characters. The constant term cancels the change of metric.
-/

noncomputable section
open NumberField SharedLean.CM Module Finset
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 1700000 in
theorem MeanFormula.sum_height (hm : MeanFormula K) : SumHeightFormula K := by
  let η : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hh : RealAverage K typeHeight := (realAverage_iff K _).mpr hm
  have ht : AbelianTheta (quadraticBase K) K := by
    rw [quadraticBase_eq]
    have := lineField_real (1 : K ≃ₐ[ℚ] K)
    exact abelian_theta_of_gaussian _ (Ray.gaussian _)
  have hav := (hh.to_complex K ht).to_group η
  have hne : (Fintype.card (conjugation K).CMType : ℂ) ≠ 0 := by
    let _ := (conjugation K).type_exists
    exact_mod_cast Fintype.card_ne_zero
  have hav' := (div_eq_iff hne).mp hav
  have hdeg : (finrank ℚ K : ℂ) = 2 * genus (K ≃ₐ[ℚ] K) := by
    rw [genus,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    ring
  unfold SumHeightFormula
  rw [← (typeEquiv K η).symm.sum_comp (fun S => (stableFaltingsHeight S : ℂ)),
      ← (typeEquiv K η).symm.sum_comp canonicalArtinHeight]
  simp only [stableFaltingsHeight,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_ofNat,← artinHeightAt_eq_canonical (AlgHom.id ℚ K) η,
    artinHeightAt,split_total,Equiv.apply_symm_apply,sum_sub_distrib,sum_neg_distrib,
    ← sum_div,← map_sum,sum_total,map_add,map_smul,smul_eq_mul,conductor_one,
    artinZ_trivial,trivial_log_derivative,sum_const,card_univ,nsmul_eq_mul]
  unfold heightOnTypes at hav'
  rw [hav',hdeg]
  ring

end Colmez
