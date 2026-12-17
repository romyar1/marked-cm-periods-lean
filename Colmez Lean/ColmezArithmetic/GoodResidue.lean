import ColmezArithmetic.GoodTranslate
import Colmez.MatrixFactors

/-!
# Residual consequences of the scalar adjunction comparison

At a nonintegral factor the two scalar actions have the same
residue. The residue field used here is that of all of O_{C_p}.
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixCongruence MatrixFactors IsLocalRing PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]

theorem residue_zero (a : valRingCp p) :
    residue (valRingCp p) a = 0 ↔ ‖(a : ℂ_[p])‖ < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    isUnit_integer_iff_norm_eq_one, (mem_valRingCp.mp a.property).lt_iff_ne]

theorem residue_char : CharP (ResidueField (valRingCp p)) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast (residue (valRingCp p)), residue_zero]
  exact norm_p_lt_one

theorem distance_lt_one {F : PowerSeries ℂ_[p]} (h0 : coeff 0 F = 1)
    (ha : MatrixFactors.Additive (valRingCp p) F)
    (hn : ∃ n, coeff n F ∉ valRingCp p)
    {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : Compared (integralSeries (valRingCp p)) (rescale x F) (rescale y F)) :
    ‖y - x‖ < 1 := by
  let a : valRingCp p := ⟨x,mem_valRingCp.mpr hx⟩
  let b : valRingCp p := ⟨y,mem_valRingCp.mpr hy⟩
  have hr := residue_eq_of_comparison h0 ha hn (x := a) (y := b) he
  exact (residue_zero (b - a)).mp (by rw [map_sub,hr,sub_self])

end Colmez.Local.Good
