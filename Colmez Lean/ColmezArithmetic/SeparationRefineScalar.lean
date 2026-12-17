import ColmezArithmetic.GoodBottomValues
import ColmezArithmetic.GoodThetaScalar
import ColmezArithmetic.SeparationVacuumStage

/-!
# The trace-one element on the marked lattice

The identity for the Weil parameter identifies the integral bottom
scalar with the characteristic used by the Appell–Humbert factor.
-/
noncomputable section
open New NumberField SharedLean.CM
namespace Colmez.ChosenBottom.Stage
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} (s : a.Stage x)

def traceScalar : 𝓞 s.L := by
  let _ := a.t
  exact s.bottomScalar a.data.thetaScalar

theorem traceScalar_trace : s.traceScalar + star s.traceScalar = 1 := by
  let _ := a.t
  have h : (a.data.thetaScalar : a.F) + star (a.data.thetaScalar : a.F) = 1 :=
    congrArg (fun u : 𝓞 a.F => (u : a.F)) a.data.thetaScalar_trace
  apply RingOfIntegers.ext
  change algebraMap a.F s.L (a.data.thetaScalar : a.F) +
    star (algebraMap a.F s.L (a.data.thetaScalar : a.F)) = 1
  rw [← map_star_CM,← map_add,h,map_one]

theorem traceScalar_eq [W : WeilData s.L] (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) :
    (s.traceScalar : s.L) = WeilData.traceOne := by
  let _ := a.t
  change algebraMap a.F s.L (a.data.thetaScalar : a.F) = (1 - W.j⁻¹) / 2
  rw [a.data.thetaScalar_coe,map_div₀,map_add,map_one,map_ofNat,hj,inv_div,div_neg,div_one,sub_neg_eq_add]
  rfl

end Colmez.ChosenBottom.Stage
