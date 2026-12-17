import ColmezArithmetic.GoodAdditionLinear

/-!
# An integral addition map and multiplication by two before scalar extension
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse

variable {T : Type} [Fintype T] [DecidableEq T] {p : ℕ} [Fact p.Prime]

def blockwise (D : T → MvPowerSeries T (valRingCp p)) (j : Triple T) :
    MvPowerSeries (Triple T) (valRingCp p) :=
  (D j.2).subst (block j.1)

/-- The two maps need only have the right first derivatives and obey
the identity [2](X + Y) = [2]X + [2]Y. The third variable in the
addition map is unused in the geometric application. -/
structure IntegralLaw (T : Type) [Fintype T] [DecidableEq T] (p : ℕ) [Fact p.Prime] where
  D : T → MvPowerSeries T (valRingCp p)
  A : T → MvPowerSeries (Triple T) (valRingCp p)
  zeroD : ∀ t, (D t).constantCoeff = 0
  zeroA : ∀ t, (A t).constantCoeff = 0
  firstD : ∀ t j, coeff (Finsupp.single j 1) (D t) = if j = t then 2 else 0
  firstA : jac A = jac (fun i => block (R := valRingCp p) 0 i + block 1 i)
  commutes : ∀ t, (D t).subst A = (A t).subst (blockwise D)

namespace IntegralLaw
variable (H : IntegralLaw T p)

def dbl (t : T) : MvPowerSeries T ℂ_[p] := seriesToCp (H.D t)
def add (t : T) : MvPowerSeries (Triple T) ℂ_[p] := seriesToCp (H.A t)

theorem dbl_zero (t : T) : (H.dbl t).constantCoeff = 0 := by
  simp [dbl,seriesToCp,H.zeroD]

theorem add_zero (t : T) : (H.add t).constantCoeff = 0 := by
  simp [add,seriesToCp,H.zeroA]

theorem dbl_linear (t j : T) :
    coeff (Finsupp.single j 1) (H.dbl t) = if j = t then 2 else 0 := by
  simp only [dbl,seriesToCp,coeff_map,H.firstD]
  split
  · rw [show (2 : valRingCp p) = 1 + 1 by ring,map_add,map_one,one_add_one_eq_two]
  exact map_zero _

theorem add_linear : jac H.add = jac (linear (1 : T → ℂ_[p]) 1 0) := by
  rw [addition_linear]
  ext t j
  have he := congrArg (fun M => (valRingCp p).subtype (M t j)) H.firstA
  rw [jac_apply,jac_apply] at he
  rw [jac_apply,jac_apply,add,seriesToCp,coeff_map,he,← coeff_map]
  simp [block]

theorem dbl_add (t : T) : (H.dbl t).subst H.add = (H.add t).subst (triple H.dbl) := by
  have hz (i : Triple T) : (blockwise H.D i).constantCoeff = 0 :=
    constantCoeff_subst_eq_zero (block_subst _) (fun _ => by simp [block]) (H.zeroD _)
  have h := congrArg seriesToCp (H.commutes t)
  simp only [seriesToCp,map_subst (hasSubst_of_constantCoeff_zero H.zeroA),
    map_subst (hasSubst_of_constantCoeff_zero hz)] at h
  simp only [blockwise,map_subst (block_subst _)] at h
  simp only [block,map_X] at h
  exact h

end IntegralLaw

end Colmez.Local.Good
