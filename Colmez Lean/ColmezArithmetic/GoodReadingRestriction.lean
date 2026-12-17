import ColmezArithmetic.GoodReadingRay
import ColmezArithmetic.GoodPointJet
import ColmezArithmetic.OrdinaryLog

/-!
# The dual number of a complex line in a formal disc
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries Colmez.Vacuum SeriesPoint Ordinary

variable {I : Type} [Fintype I] (v : I → ℂ)

def rayMap : MvPowerSeries I ℂ →+* PowerSeries ℂ :=
  (rename (R := ℂ) (fun _ : I => ())).toRingHom.comp (rescale v)

theorem rayMap_apply (F : MvPowerSeries I ℂ) : rayMap v F = line v F := rfl

theorem rayMap_C (x : ℂ) : rayMap v (C x) = PowerSeries.C x := by
  rw [rayMap_apply,line_subst,subst_C]
  rfl

omit [Fintype I] in
private theorem hsub (i : I) :
    constantCoeff (v i • (PowerSeries.X : PowerSeries ℂ)) = 0 := by
  simp [PowerSeries.X]

theorem rayMap_rescale (a : ℂ) :
    (PowerSeries.rescale a).comp (rayMap v) =
      (rayMap v).comp (rescale (fun _ => a)) := by
  apply RingHom.ext
  intro F
  rw [RingHom.comp_apply,RingHom.comp_apply,rayMap_apply,rayMap_apply,
    PowerSeries.rescale_eq,line_subst,line_subst,rescale_eq_subst,rescale_eq_subst,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (hsub v)) (.smul_X _),
    subst_comp_subst_apply (.smul_X _) (hasSubst_of_constantCoeff_zero (hsub v))]
  congr 1
  funext i
  rw [Pi.smul_apply',subst_smul,subst_smul,subst_X (hasSubst_of_constantCoeff_zero (hsub v)),
    PowerSeries.X,subst_X (.smul_X _),Pi.smul_apply',smul_comm]
  · exact hasSubst_of_constantCoeff_zero (hsub v)
  · exact .smul_X _

theorem rayMap_zero (F : MvPowerSeries I ℂ) :
    PowerSeries.constantCoeff (rayMap v F) = F.constantCoeff := by
  rw [rayMap_apply,line_subst]
  exact origin_subst _ (hsub v) F

theorem rayMap_first (F : MvPowerSeries I ℂ) :
    PowerSeries.coeff 1 (rayMap v F) = (jet (RingHom.id ℂ) v F).snd := by
  have h₁ (G : PowerSeries ℂ) : PowerSeries.coeff 1 G = constantCoeff (pderiv () G) := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv]
    simp [PowerSeries.coeff]
  rw [h₁,rayMap_apply,line_subst,pderiv_subst (hasSubst_of_constantCoeff_zero (hsub v)),map_sum,
    jet_apply,jetVal_snd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,origin_subst _ (hsub v)]
  simp [PowerSeries.X]

end Colmez.Local.FrameReading
