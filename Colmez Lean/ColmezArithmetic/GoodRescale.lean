import ColmezArithmetic.GoodInversion

/-!
# The original three-block identities in arbitrary scaled Lie variables
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary

variable {K I σ τ : Type} [NormedField K] [Fintype I]
    {F : MvPowerSeries I K} {V : MvPowerSeries (Triple I) K}

def tripleScale (t : I → K) : Triple I → K := fun i => t i.2

theorem rescale_pull (t a b c : I → K) (F : MvPowerSeries I K) :
    rescale (tripleScale t) (pull a b c F) = pull a b c (rescale t F) := by
  have hl := hasSubst_of_constantCoeff_zero (linear_zero a b c)
  have ht := HasSubst.smul_X (tripleScale t)
  rw [pull,substAlgHom_apply,substAlgHom_apply,rescale_eq_subst,rescale_eq_subst,
    subst_comp_subst_apply hl ht,subst_comp_subst_apply (HasSubst.smul_X _) hl]
  congr 1
  funext i
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul hl,subst_X hl,subst_C,
    linear,subst_add ht,subst_mul ht,subst_X ht,tripleScale]
  ring

theorem rescale_cube (t : I → K) (h : Ordinary.Cube F V) :
    Ordinary.Cube (rescale t F) (rescale (tripleScale t) V) := by
  have he := congrArg (rescale (tripleScale t)) h
  simpa only [Ordinary.Cube,map_mul,rescale_pull] using he

theorem rescale_inverse (t : I → K) (h : Ordinary.Inversion F V) :
    Ordinary.Inversion (rescale t F) (rescale (tripleScale t) V) := by
  have he := congrArg (rescale (tripleScale t)) h
  simpa only [Ordinary.Inversion,map_mul,rescale_pull] using he

theorem rescale_adjoint (t : I → K) {a b : I → K} (h : Ordinary.Adjunction F V a b) :
    Ordinary.Adjunction (rescale t F) (rescale (tripleScale t) V) a b := by
  have he := congrArg (rescale (tripleScale t)) h
  simpa only [Ordinary.Adjunction,map_mul,rescale_pull] using he

variable [Fintype τ] {p : ℕ} [Fact p.Prime]

theorem rescale_subst {u : τ → MvPowerSeries σ ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)
    (t : σ → ℂ_[p]) (G : MvPowerSeries τ ℂ_[p]) :
    rescale t (G.subst u) = G.subst (fun i => rescale t (u i)) := by
  rw [rescale_eq_subst,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu) (HasSubst.smul_X _)]
  simp_rw [rescale_eq_subst]

theorem scaled_smooth_integral {u : τ → MvPowerSeries σ ℂ_[p]}
    {hu : ∀ i, (u i).constantCoeff = 0} {t : σ → ℂ_[p]}
    (hi : ∀ i, Integral (rescale t (u i))) {G : MvPowerSeries σ ℂ_[p]}
    (hg : G ∈ SmoothChart.functions u hu) : Integral (rescale t G) := by
  obtain ⟨g,rfl⟩ := (SmoothChart.mem_iff u hu).mp hg
  rw [rescale_subst hu]
  refine integral_subst ⟨fun i => by simp [hu],hi⟩ ?_
  intro d
  simpa [seriesToCp] using mem_valRingCp.mp (coeff d g).property

end Colmez.Local.Good
