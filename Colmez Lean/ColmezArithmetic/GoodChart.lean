import ColmezArithmetic.GoodRescale

/-!
# Pulling smooth comparison units back to the scaled Cartier disc
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary SmoothChart

variable {p : ℕ} [Fact p.Prime] {I τ : Type} [Fintype I] [Fintype τ]

theorem block_scale (t : I → ℂ_[p]) (k : Fin 3) (G : MvPowerSeries I ℂ_[p]) :
    rescale (tripleScale t) (G.subst (block k)) = (rescale t G).subst (block k) := by
  rw [rescale_eq_subst,rescale_eq_subst,
    subst_comp_subst_apply (block_subst _) (HasSubst.smul_X _),
    subst_comp_subst_apply (HasSubst.smul_X _) (block_subst _)]
  congr 1
  funext i
  have h := block_subst (R := ℂ_[p]) (σ := I) k
  have ht := HasSubst.smul_X (tripleScale t)
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul h,subst_X h,subst_C,
    block,subst_X ht,tripleScale]

omit [Fintype I] in
theorem admissible_block (k : Fin 3) : Admissible (block (σ := I) (R := ℂ_[p]) k) := by
  classical
  refine ⟨fun _ => by simp [block],fun i d => ?_⟩
  rw [block,coeff_X]; split <;> simp

theorem scaled_triple {A : Parameters I τ p} {t : I → ℂ_[p]}
    (ht : ∀ i, Integral (rescale t (A.u i))) (i : Triple τ) :
    Integral (rescale (tripleScale t) (triple A.u i)) := by
  rw [triple,block_scale]
  exact integral_subst (admissible_block _) (ht _)

theorem scaled_comparison {A : Parameters I τ p} {t : I → ℂ_[p]}
    (ht : ∀ i, Integral (rescale t (A.u i))) {V : MvPowerSeries (Triple I) ℂ_[p]}
    (h : A.Comparison V) : Integral (rescale (tripleScale t) V) :=
  scaled_smooth_integral (hu := triple_zero A.zero) (scaled_triple ht) h.2

end Colmez.Local.Good
