import ColmezArithmetic.GoodChart

/-!
# Smooth translates and matrix products in the original coordinates
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary Finset

variable {p : ℕ} [Fact p.Prime] {I T m n : Type} [Fintype I] [Fintype T] [Fintype m] [Fintype n]
    {U V : MvPowerSeries I ℂ_[p]} {A : Parameters I T p} {t : I → ℂ_[p]}

/-- Prime-to-p theta displacement with a smooth integral coefficient
on the original disc. -/
def SmoothDisplacement (A : Parameters I T p) (U V : MvPowerSeries I ℂ_[p]) : Prop :=
  ∃ (d : ℕ) (G : MvPowerSeries I ℂ_[p]), p.Coprime d ∧ G ∈ SmoothChart.functions A.u A.zero ∧
    rescale (fun _ => (d : ℂ_[p])) V = U ^ (d^2) * G

/-- The input expansion makes no reference to the scale t. -/
def SmoothMatrix (A : Parameters I T p) (U : MvPowerSeries I ℂ_[p])
    (G : MvPowerSeries (I × m × n) ℂ_[p]) : Prop :=
  ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries I ℂ_[p]) (w : Fin k → valRingCp p),
    G = ∑ j, C (w j : ℂ_[p]) * ∏ c, injectCell c (V j c) ∧
    ∀ j c, SmoothDisplacement A U (V j c)

omit [Fintype I] in
theorem SmoothDisplacement.scale (ht : ∀ i, Integral (rescale t (A.u i)))
    (h : SmoothDisplacement A U V) : Displacement (rescale t U) (rescale t V) := by
  obtain ⟨d,G,hd,hG,he⟩ := h
  have hi := scaled_smooth_integral ht hG
  let g : MvPowerSeries I (valRingCp p) := fun a => ⟨coeff a (rescale t G),mem_valRingCp.mpr (hi a)⟩
  have hg : seriesToCp g = rescale t G := by
    ext a; rw [seriesToCp,coeff_map]; rfl
  refine ⟨d,g,hd,?_⟩
  rw [rescale_rescale, mul_comm t,← rescale_rescale,he,map_mul,map_pow,hg]

omit [Fintype m] [Fintype n] in
theorem injectCell_scale (c : m × n) (t : I → ℂ_[p]) (V : MvPowerSeries I ℂ_[p]) :
    rescale (fun z => t z.1) (injectCell c V) = injectCell c (rescale t V) := by
  have h : HasSubst (fun i => (X (i,c) : MvPowerSeries (I × m × n) ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have ht := HasSubst.smul_X (fun z : I × m × n => t z.1)
  rw [injectCell,injectCell,rescale_eq_subst,rescale_eq_subst,
    subst_comp_subst_apply h ht,subst_comp_subst_apply (HasSubst.smul_X _) h]
  congr 1
  funext i
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul h,subst_X h,subst_C,subst_X ht]

theorem SmoothMatrix.scale (ht : ∀ i, Integral (rescale t (A.u i)))
    {G : MvPowerSeries (I × m × n) ℂ_[p]} (h : SmoothMatrix A U G) :
    DisplacedExpansion (rescale t U) t G := by
  obtain ⟨k,V,w,rfl,hV⟩ := h
  refine ⟨k,fun j c => rescale t (V j c),w,?_,fun j c => (hV j c).scale ht⟩
  simp only [map_sum,map_mul,map_prod,injectCell_scale]
  simp only [rescale_eq_subst,subst_C]

end Colmez.Local.Good
