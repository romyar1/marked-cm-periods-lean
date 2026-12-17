import ColmezArithmetic.GoodArguments

/-!
# Specialization of the three independent blocks in the cube identity
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Ordinary Finset

variable {K I σ : Type} [NormedField K] [Fintype I]
    {F : MvPowerSeries I K} {X Y Z : I → MvPowerSeries σ K}

def blocks (X Y Z : I → MvPowerSeries σ K) : Triple I → MvPowerSeries σ K :=
  fun j => if j.1 = 0 then X j.2 else if j.1 = 1 then Y j.2 else Z j.2

omit [Fintype I] in
theorem Admissible.blocks (hx : Admissible X) (hy : Admissible Y) (hz : Admissible Z) :
    Admissible (Good.blocks X Y Z) := by
  constructor
  · intro j; unfold Good.blocks; split; exact hx.zero _
    split; exact hy.zero _; exact hz.zero _
  · intro j; unfold Good.blocks; split; exact hx.integral _
    split; exact hy.integral _; exact hz.integral _

def act (a : I → K) (X : I → MvPowerSeries σ K) : I → MvPowerSeries σ K :=
  fun i => C (a i) * X i

omit [Fintype I] in
@[simp] theorem act_zero (X : I → MvPowerSeries σ K) : act 0 X = 0 := by
  ext1; simp [act]

omit [Fintype I] in
@[simp] theorem act_one (X : I → MvPowerSeries σ K) : act 1 X = X := by
  ext1; simp [act]

omit [Fintype I] in
theorem act_origin (a : I → K) (hx : Admissible X) (i : I) :
    constantCoeff (act a X i) = 0 := by simp [act,hx.zero]

theorem pull_blocks (hx : Admissible X) (hy : Admissible Y) (hz : Admissible Z)
    (a b c : I → K) (F : MvPowerSeries I K) :
    (pull a b c F).subst (blocks X Y Z) = F.subst (act a X + act b Y + act c Z) := by
  rw [pull,substAlgHom_apply,subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (linear_zero a b c)) (hx.blocks hy hz).has]
  congr 1
  funext i
  simp only [linear,subst_add (hx.blocks hy hz).has,subst_mul (hx.blocks hy hz).has,
    subst_X (hx.blocks hy hz).has,subst_C]
  rfl

theorem subst_unit (hf : F.constantCoeff = 1) (hx : Admissible X) : IsUnit (F.subst X) :=
  isUnit_iff_constantCoeff.mpr (by rw [origin_subst _ hx.zero,hf]; simp)

theorem subst_act_unit (hf : F.constantCoeff = 1) (hx : Admissible X) (a : I → K) :
    IsUnit (F.subst (act a X)) :=
  isUnit_iff_constantCoeff.mpr (by rw [origin_subst _ (act_origin a hx),hf]; simp)

theorem difference_act_mul (hf : F.constantCoeff = 1) (hx : Admissible X) (hy : Admissible Y)
    (a b : I → K) :
    difference F (act a X) (act b Y) * (F.subst (act a X) * F.subst (act b Y)) =
      F.subst (act a X + act b Y) := by
  rw [difference,mul_assoc,MvPowerSeries.inv_mul_cancel _ (by
    simp [origin_subst _ (act_origin a hx),origin_subst _ (act_origin b hy),hf]),mul_one]

end Colmez.Local.Good
