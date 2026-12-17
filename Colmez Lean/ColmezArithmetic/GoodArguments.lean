import ColmezArithmetic.FixedTranslate
import ColmezArithmetic.OrdinaryCube

/-!
# Integral substitutions and the second multiplicative difference
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Ordinary Finset

variable {K I σ τ : Type} [NormedField K] [IsUltrametricDist K] [Fintype I]
    {F G : MvPowerSeries I K} {X Y : I → MvPowerSeries σ K}

/-- Coordinates on the original Cartier disc. -/
structure Admissible (X : I → MvPowerSeries σ K) : Prop where
  zero : ∀ i, (X i).constantCoeff = 0
  integral : ∀ i, Integral (X i)

omit [IsUltrametricDist K] in
theorem Admissible.has (h : Admissible X) : HasSubst X := hasSubst_of_constantCoeff_zero h.zero

omit [IsUltrametricDist K] [Fintype I] in
theorem admissible_zero : Admissible (0 : I → MvPowerSeries σ K) :=
  ⟨fun _ => by simp,fun _ _ => by simp⟩

omit [Fintype I] in
theorem Admissible.add (hx : Admissible X) (hy : Admissible Y) : Admissible (X + Y) := by
  refine ⟨fun i => by simp [hx.zero,hy.zero],?_⟩
  intro i d
  rw [Pi.add_apply,map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.integral i d) (hy.integral i d))

theorem integral_subst (hx : Admissible X) (hf : Integral F) : Integral (F.subst X) := by
  intro d
  rw [coeff_subst hx.has, finsum_eq_sum _ (coeff_subst_finite hx.has _ _)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro m _
  rw [smul_eq_mul,norm_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf m)).trans
    (Integral.prod (fun i => (hx.integral i).pow (m i)) d)

theorem equiv_subst (hx : Admissible X) (he : Equivalent F G) :
    Equivalent (F.subst X) (G.subst X) := by
  obtain ⟨U,hu,hU,rfl⟩ := he
  exact ⟨_,(origin_subst _ hx.zero _).trans hu,integral_subst hx hU,subst_mul hx.has _ _⟩

variable (F X Y)

def difference : MvPowerSeries σ K :=
  F.subst (X + Y) * (F.subst X * F.subst Y)⁻¹

omit [IsUltrametricDist K] [Fintype I] in
theorem difference_comm : difference F X Y = difference F Y X := by
  rw [difference,difference,add_comm X,mul_comm (F.subst X)]

variable {F X Y}

omit [IsUltrametricDist K] in
theorem difference_zero (hf : F.constantCoeff = 1) (hy : Admissible Y) :
    difference F 0 Y = 1 := by
  rw [difference,zero_add,subst_zero_eq_C_constantCoeff,hf,map_one,map_one,one_mul,
    MvPowerSeries.mul_inv_cancel _ (by rw [origin_subst _ hy.zero,hf]; simp)]

theorem difference_origin (hf : F.constantCoeff = 1) (hx : Admissible X) (hy : Admissible Y) :
    constantCoeff (difference F X Y) = 1 := by
  simp [difference, origin_subst _ (hx.add hy).zero,origin_subst _ hx.zero,
    origin_subst _ hy.zero,hf]

omit [IsUltrametricDist K] in
theorem difference_mul (hf : F.constantCoeff = 1) (hx : Admissible X) (hy : Admissible Y) :
    difference F X Y * (F.subst X * F.subst Y) = F.subst (X + Y) := by
  rw [difference,mul_assoc,MvPowerSeries.inv_mul_cancel _ (by
    simp [origin_subst _ hx.zero,origin_subst _ hy.zero,hf]),mul_one]

end Colmez.Local.Good
