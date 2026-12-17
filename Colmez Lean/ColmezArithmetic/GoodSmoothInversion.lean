import ColmezArithmetic.GoodSmoothRatio

/-!
# Extending a one-variable inversion comparison to the cube
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {F : MvPowerSeries I ℂ_[p]}

theorem pull_first (a : I → ℂ_[p]) (F : MvPowerSeries I ℂ_[p]) :
    (rescale a F).subst (block 0) = pull a 0 0 F := by
  rw [pull,substAlgHom_apply,rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X _) (block_subst _)]
  congr 1
  funext j
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul (block_subst 0),subst_C,
    subst_X (block_subst 0),linear,Pi.zero_apply,map_zero,zero_mul,add_zero]
  rfl

theorem inversion_of_smooth_ratio (h : SmoothRatio P (rescale (-1) F) F) :
    ∃ V, P.Comparison V ∧ Inversion F V := by
  obtain ⟨U,hU,hu,he⟩ := h
  refine ⟨U.subst (block 0),⟨(origin_subst _ (fun _ => by simp [block]) _).trans hU,
    SmoothChart.copy P.zero 0 hu⟩,?_⟩
  rw [Inversion,← pull_first,← pull_first,rescale_one,RingHom.id_apply,he,
    subst_mul (block_subst _)]

end Colmez.Local.Good
