import ColmezArithmetic.GoodRename

/-!
# Functoriality of all three comparisons under a scaled coordinate inclusion
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart

variable {p : ℕ} [Fact p.Prime] {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (f : I → J) (a : valRingCp p) (n : ℕ)
    {U : MvPowerSeries I ℂ_[p]} {V : MvPowerSeries (Triple I) ℂ_[p]}

theorem change_pull (b c d : J → ℂ_[p]) (G : MvPowerSeries I ℂ_[p]) :
    pull b c d (change f a G) = change (copyMap f) a (pull (b ∘ f) (c ∘ f) (d ∘ f) G) := by
  have hl := hasSubst_of_constantCoeff_zero (linear_zero b c d)
  have ht := along_has (copyMap f) a
  unfold pull change
  simp only [substAlgHom_apply]
  rw [subst_comp_subst_apply (along_has _ _) hl,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (linear_zero _ _ _)) ht]
  congr 1
  funext i
  rw [along,subst_mul hl,subst_C,subst_X hl]
  simp only [linear,subst_add ht,subst_mul ht,subst_C,subst_X ht,Function.comp_apply]
  simp only [along,copyMap,Prod.map_apply,id_eq]
  ring

theorem change_cube (h : Cube U V) :
    Cube (change f a U ^ n) (change (copyMap f) a V ^ n) := by
  have he := congrArg (fun G => change (copyMap f) a G ^ n) h
  simp only [Cube,map_pow,change_pull]
  simp only [map_mul,mul_pow] at he
  exact he

theorem change_inverse (h : Inversion U V) :
    Inversion (change f a U ^ n) (change (copyMap f) a V ^ n) := by
  have he := congrArg (fun G => change (copyMap f) a G ^ n) h
  simp only [Inversion,map_pow,change_pull]
  simp only [map_mul,mul_pow] at he
  exact he

theorem change_rosati (b c : J → ℂ_[p]) (h : Adjunction U V (b ∘ f) (c ∘ f)) :
    Adjunction (change f a U ^ n) (change (copyMap f) a V ^ n) b c := by
  have he := congrArg (fun G => change (copyMap f) a G ^ n) h
  simp only [Adjunction,map_pow,change_pull]
  simp only [map_mul,mul_pow] at he
  exact he

theorem change_power {A : Parameters I T p} (h : A.Comparison V) :
    (changed f a A).Comparison (change (copyMap f) a V ^ n) := by
  have hc := change_comparison f a A h
  exact ⟨by rw [map_pow,hc.1,one_pow],Subring.pow_mem _ hc.2 n⟩

end Colmez.Local.Good
