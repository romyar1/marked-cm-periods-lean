import ColmezArithmetic.SeparationBottom

/-!
# The integral trace-one scalar of the symmetric theta line
-/

noncomputable section
open New NumberField SharedLean.CM
namespace Colmez.BottomData

variable {K F : Type} [Field K] [CMType K] [Field F] [CMType F] (d : BottomData K F)

/-- Half of one plus the purely imaginary element of the bottom data. -/
def thetaScalar : 𝓞 F := 1 + d.odd.choose

theorem two_mul_thetaScalar : 2 * d.thetaScalar = 1 + d.r := by
  unfold thetaScalar
  rw [mul_add,mul_one,← d.odd.choose_spec]
  ring

theorem thetaScalar_trace : d.thetaScalar + star d.thetaScalar = 1 := by
  have hc := congrArg star d.two_mul_thetaScalar
  rw [star_add,star_one,d.imaginary,star_mul',star_ofNat] at hc
  apply mul_left_cancel₀ (by norm_num : (2 : 𝓞 F) ≠ 0)
  linear_combination d.two_mul_thetaScalar + hc

theorem thetaScalar_coe : (d.thetaScalar : F) = (1 + (d.r : F)) / 2 := by
  have he : 2 * (d.thetaScalar : F) = 1 + (d.r : F) := by
    simpa [map_ofNat,RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 F) F) d.two_mul_thetaScalar
  linear_combination he / 2

end Colmez.BottomData
