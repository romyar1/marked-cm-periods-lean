import ColmezArithmetic.GoodAddition

/-!
# Composition of smooth formal pullbacks
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary

variable {I T J S : Type} [Fintype I] [Fintype T] [Fintype S] {p : ℕ} [Fact p.Prime]
    {A : T → MvPowerSeries I ℂ_[p]} {B : S → MvPowerSeries J ℂ_[p]}
    {ha : ∀ i, (A i).constantCoeff = 0} {hb : ∀ i, (B i).constantCoeff = 0}

/-- Smooth pullbacks are closed under composition, including when
the source and target differ in dimension. -/
theorem smooth_substitution {W : I → MvPowerSeries J ℂ_[p]}
    (h₀ : ∀ j, (W j).constantCoeff = 0)
    (hw : ∀ i, (A i).subst W ∈ functions B hb)
    {G : MvPowerSeries I ℂ_[p]} (hg : G ∈ functions A ha) :
    G.subst W ∈ functions B hb := by
  obtain ⟨g,rfl⟩ := (mem_iff _ _).mp hg
  choose H hH using fun i => (mem_iff _ _).mp (hw i)
  have hz : ∀ i, (H i).constantCoeff = 0 := by
    intro i
    have he := congrArg constantCoeff (hH i)
    rw [origin_subst _ hb,origin_subst _ h₀,ha] at he
    exact Subtype.ext he
  refine (mem_iff _ _).mpr ⟨g.subst H,?_⟩
  have hB := hasSubst_of_constantCoeff_zero hb
  have hH' : HasSubst (fun i => seriesToCp (H i)) :=
    hasSubst_of_constantCoeff_zero (fun i => by simp [seriesToCp,hz])
  have hm : seriesToCp (g.subst H) = (seriesToCp g).subst (fun i => seriesToCp (H i)) :=
    MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hz) g
  rw [hm,subst_comp_subst_apply hH' hB,subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero ha) (hasSubst_of_constantCoeff_zero h₀)]
  simp only [hH]

theorem smooth_rescale {D : S → MvPowerSeries I ℂ_[p]}
    {hd : ∀ i, (D i).constantCoeff = 0} {u : I → ℂ_[p]}
    (hu : ∀ i, rescale u (A i) ∈ functions D hd)
    {G : MvPowerSeries I ℂ_[p]} (hg : G ∈ functions A ha) :
    rescale u G ∈ functions D hd := by
  simp only [rescale_eq_subst] at hu ⊢
  exact smooth_substitution (fun i => by simp [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul]) hu hg

end Colmez.Local.Good
