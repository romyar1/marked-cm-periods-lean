import ColmezArithmetic.GoodUnscaled

/-!
# Placing a restricted frame in one cell of the original matrix
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed

variable {p : ℕ} [Fact p.Prime] {I m n : Type} [Fintype I]
    (c : m × n) {F G : MvPowerSeries I ℂ_[p]}

def cellVars (c : m × n) : I → MvPowerSeries (I × m × n) ℂ_[p] :=
  fun i => X (i,c)

omit [Fintype I] in
theorem cell_admissible : Admissible (cellVars (I := I) (p := p) c) := by
  classical
  refine ⟨fun _ => by simp [cellVars],fun i d => ?_⟩
  rw [cellVars,coeff_X]; split <;> simp

theorem cell_origin (F : MvPowerSeries I ℂ_[p]) :
    constantCoeff (injectCell c F) = F.constantCoeff :=
  Ordinary.origin_subst (cellVars c) (cell_admissible c).zero F

theorem cell_rescale (x : I × m × n → ℂ_[p]) (F : MvPowerSeries I ℂ_[p]) :
    rescale x (injectCell c F) = injectCell c (rescale (fun i => x (i,c)) F) := by
  have h := (cell_admissible (I := I) (p := p) c).has
  have ht := HasSubst.smul_X x
  change rescale x (F.subst (cellVars c)) =
    (rescale (fun i => x (i,c)) F).subst (cellVars c)
  rw [rescale_eq_subst,rescale_eq_subst,
    subst_comp_subst_apply h ht,subst_comp_subst_apply (HasSubst.smul_X _) h]
  congr 1
  funext i
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul h,subst_X h,subst_C]
  rw [cellVars,subst_X ht]
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul]

theorem cell_mul (F G : MvPowerSeries I ℂ_[p]) :
    injectCell c (F * G) = injectCell c F * injectCell c G :=
  subst_mul (cell_admissible c).has _ _

theorem cell_pow (F : MvPowerSeries I ℂ_[p]) (k : ℕ) :
    injectCell c (F ^ k) = injectCell c F ^ k :=
  subst_pow (cell_admissible c).has _ _

theorem cell_biform (x y : I × m × n → ℂ_[p]) (hf : F.constantCoeff = 1) :
    biform (injectCell c F) x y =
      injectCell c (biform F (fun i => x (i,c)) (fun i => y (i,c))) := by
  have ho : constantCoeff (injectCell c F) = 1 := (cell_origin c F).trans hf
  have hu : IsUnit (rescale x (injectCell c F) * rescale y (injectCell c F)) :=
    isUnit_iff_constantCoeff.mpr (by simp [ho])
  apply hu.mul_right_cancel
  rw [biform_mul _ _ ho,cell_rescale,cell_rescale,cell_rescale,← cell_mul,← cell_mul,
    biform_mul _ _ hf]
  rfl

theorem cell_equiv (h : Equivalent F G) :
    Equivalent (injectCell c F) (injectCell c G) := equiv_subst (cell_admissible c) h

theorem cell_cube (hf : F.constantCoeff = 1) (hc : Fixed.Cube F) :
    Fixed.Cube (injectCell c F) := by
  intro x y z hx hy hz
  rw [cell_biform c _ _ hf,cell_biform c _ _ hf,cell_biform c _ _ hf,← cell_mul]
  exact cell_equiv c (hc (fun i => x (i,c)) (fun i => y (i,c)) (fun i => z (i,c))
    (fun i => hx _) (fun i => hy _) (fun i => hz _))

theorem cell_displacement (h : Displacement F G) :
    Displacement (injectCell c F) (injectCell c G) := by
  obtain ⟨d,g,hd,he⟩ := h
  have hi : Integral (injectCell c (seriesToCp g)) := by
    apply integral_subst (cell_admissible c)
    intro j
    simpa [seriesToCp] using mem_valRingCp.mp (coeff j g).property
  let k : MvPowerSeries (I × m × n) (valRingCp p) :=
    fun j => ⟨coeff j (injectCell c (seriesToCp g)),mem_valRingCp.mpr (hi j)⟩
  have hk : seriesToCp k = injectCell c (seriesToCp g) := by
    ext j; rw [seriesToCp,coeff_map]; rfl
  exact ⟨d,k,hd,by rw [cell_rescale,he,cell_mul,cell_pow,hk]⟩

end Colmez.Local.Good
