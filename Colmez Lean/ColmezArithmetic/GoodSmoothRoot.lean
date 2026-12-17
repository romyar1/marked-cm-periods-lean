import ColmezArithmetic.GoodClosed
import ColmezArithmetic.FixedSingle

/-!
# Prime-to-residue-characteristic roots of smooth comparison units
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Fixed Tate.FormalInverse

variable {I T : Type} {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem integral_of_power {F : MvPowerSeries T ℂ_[p]} (hF : F.constantCoeff = 1)
    (hn : ‖(n : ℂ_[p])‖ = 1) (h : Integral (F ^ n)) : Integral F := by
  classical
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd : d = 0
    · subst d; simp [hF]
    have hs := pow_sub_le hd hF ih n
    have hh := (IsUltrametricDist.norm_add_le_max (coeff d (F ^ n))
      (-(coeff d (F ^ n) - (n : ℂ_[p]) * coeff d F))).trans (max_le (h d) (by rwa [norm_neg]))
    rwa [← sub_eq_add_neg,sub_sub_cancel,norm_mul,hn,one_mul] at hh

variable [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    {P : Parameters I T p} {J : Matrix I T ℂ_[p]}

theorem smooth_of_power (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1)
    {F : MvPowerSeries I ℂ_[p]} (hF : F.constantCoeff = 1)
    (hn : ‖(n : ℂ_[p])‖ = 1) (h : F ^ n ∈ functions P.u P.zero) :
    F ∈ functions P.u P.zero := by
  obtain ⟨G,hg,_,h₁,h₂⟩ := exists_inverse P.zero hj' hj
  have hi : Integral (F.subst G) := by
    apply integral_of_power ((origin_subst _ hg F).trans hF) hn
    obtain ⟨f,he⟩ := (mem_iff _ _).mp h
    rw [← subst_pow (hasSubst_of_constantCoeff_zero hg),← he,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero P.zero)
        (hasSubst_of_constantCoeff_zero hg)]
    intro b
    simp only [h₁,subst_self,id_eq,seriesToCp,coeff_map]
    exact mem_valRingCp.mp (coeff b f).property
  let g : MvPowerSeries T (valRingCp p) := fun b =>
    ⟨coeff b (F.subst G),mem_valRingCp.mpr (hi b)⟩
  have he : seriesToCp g = F.subst G := by
    ext b
    rw [seriesToCp,coeff_map]
    rfl
  refine (mem_iff _ _).mpr ⟨g,?_⟩
  rw [he,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg)
    (hasSubst_of_constantCoeff_zero P.zero)]
  simp only [h₂,subst_self,id_eq]

end Colmez.Local.Good
