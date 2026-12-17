import ColmezArithmetic.GoodPull

/-!
# Restricting the second difference to a pair of independent formal lines
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Ordinary Finset

variable {K I σ : Type} [NormedField K] [Fintype I] [DecidableEq I]
    {F : MvPowerSeries I K} {x y : MvPowerSeries σ K}

def point (i : I) (x : MvPowerSeries σ K) : I → MvPowerSeries σ K :=
  fun j => if j = i then x else 0

omit [Fintype I] in
@[simp] theorem point_zero (i : I) : point i (0 : MvPowerSeries σ K) = 0 := by
  funext j; simp [point]

omit [Fintype I] in
theorem point_add (i : I) (x y : MvPowerSeries σ K) :
    point i (x + y) = point i x + point i y := by
  funext j
  simp only [point,Pi.add_apply]; split <;> simp

omit [Fintype I] in
theorem point_act (i : I) (a : I → K) (x : MvPowerSeries σ K) :
    act a (point i x) = point i (C (a i) * x) := by
  funext j
  by_cases hj : j = i
  · simp [act,point,hj]
  simp [act,point,hj]

omit [Fintype I] in
theorem admissible_point (i : I) (hx : x.constantCoeff = 0) (hi : Integral x) :
    Admissible (point i x) := by
  constructor
  · intro j; unfold point; split <;> simp [hx]
  · intro j; unfold point; split; exact hi
    intro d; simp

omit [Fintype I] in
theorem admissible_X (i : I) (j : σ) :
    Admissible (point i (X j : MvPowerSeries σ K)) := by
  classical
  apply admissible_point i (by simp)
  intro d
  rw [coeff_X]
  split <;> simp

theorem sum_points (Z : I → MvPowerSeries σ K) : ∑ i, point i (Z i) = Z := by
  funext j
  simp [point]

def restriction (F : MvPowerSeries I K) (i j : I) : MvPowerSeries Bool K :=
  difference F (point i (X false)) (point j (X true))

variable [IsUltrametricDist K]

theorem restriction_origin (hf : F.constantCoeff = 1) (i j : I) :
    (restriction F i j).constantCoeff = 1 :=
  difference_origin hf (admissible_X _ _) (admissible_X _ _)

omit [Fintype I] [IsUltrametricDist K] in
theorem subst_point (i : I) (j : Bool) {v : Bool → MvPowerSeries σ K} (hv : HasSubst v) :
    (fun a => (point i (X j : MvPowerSeries Bool K) a).subst v) = point i (v j) := by
  funext a
  by_cases h : a = i
  · simp [point,h,subst_X hv]
  simp only [point,ite_eq_right h,← substAlgHom_apply hv,map_zero]

theorem restriction_subst (hf : F.constantCoeff = 1) (i j : I)
    {v : Bool → MvPowerSeries σ K} (hv : ∀ b, (v b).constantCoeff = 0) :
    (restriction F i j).subst v = difference F (point i (v false)) (point j (v true)) := by
  have hs := hasSubst_of_constantCoeff_zero hv
  have hx := admissible_X (K := K) i false
  have hy := admissible_X (K := K) j true
  have he := congrArg (fun G => subst v G) (difference_mul hf hx hy)
  simp only [subst_mul hs,subst_comp_subst_apply hx.has hs,subst_comp_subst_apply hy.has hs,
    subst_comp_subst_apply (hx.add hy).has hs,Pi.add_apply,subst_add hs,
    subst_point _ _ hs] at he
  have ha (k : I) (b : Bool) (u : I) : constantCoeff (point k (v b) u) = 0 := by
    unfold point; split <;> simp [hv]
  have hu : IsUnit (F.subst (point i (v false)) * F.subst (point j (v true))) :=
    isUnit_iff_constantCoeff.mpr (by simp [origin_subst _ (ha i false),origin_subst _ (ha j true),hf])
  apply hu.mul_right_cancel
  rw [restriction]
  conv_rhs => rw [difference, mul_assoc,
    MvPowerSeries.inv_mul_cancel _ (by simp [origin_subst _ (ha i false),origin_subst _ (ha j true),hf]),
    mul_one]
  refine he.trans ?_
  congr 1
  exact congrArg₂ (· + ·) (subst_point i false hs) (subst_point j true hs)

end Colmez.Local.Good
