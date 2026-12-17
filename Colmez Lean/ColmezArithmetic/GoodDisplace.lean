import ColmezArithmetic.GoodRename
import ColmezArithmetic.GoodUnscaled

/-!
# Undoing one prime-to-p displacement on the unscaled matrix
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart

variable {p : ℕ} [Fact p.Prime] {I T m n : Type} [Fintype I] [Fintype T] [Fintype m] [Fintype n]
    {U V : MvPowerSeries I ℂ_[p]} {A : Parameters I T p}

omit [Fintype m] [Fintype n] in
theorem change_displacement (c : m × n) (a : valRingCp p) (d : ℕ)
    (ha : (d : ℂ_[p]) * a = 1) (V : MvPowerSeries I ℂ_[p]) :
    change (fun i => (i,c)) a (rescale (fun _ => (d : ℂ_[p])) V) = injectCell c V := by
  let f : I → I × m × n := fun i => (i,c)
  have hs := along_has f a
  rw [change,substAlgHom_apply,rescale_eq_subst,subst_comp_subst_apply (HasSubst.smul_X _) hs,
    injectCell]
  congr 1
  funext i
  simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul hs,subst_C,subst_X hs]
  rw [along,← mul_assoc,← map_mul,ha,map_one,one_mul]

omit [Fintype m] [Fintype n] in
theorem SmoothDisplacement.undo (c : m × n) (h : SmoothDisplacement A U V) :
    ∃ (a : valRingCp p) (l : ℕ) (g : MvPowerSeries T (valRingCp p)),
      injectCell c V = change (fun i => (i,c)) a U ^ l *
        subst (changed (fun i => (i,c)) a A).u (seriesToCp g) := by
  obtain ⟨d,G,hd,hG,he⟩ := h
  have hd₁ : ‖(d : ℂ_[p])‖ = 1 := hd.norm_natCast_eq_one _
  let a : valRingCp p := ⟨(d : ℂ_[p])⁻¹, mem_valRingCp.mpr (by simp [hd₁])⟩
  have ha : (d : ℂ_[p]) * a = 1 := mul_inv_cancel₀
    (norm_ne_zero_iff.mp (by rw [hd₁]; exact one_ne_zero))
  let f : I → I × m × n := fun i => (i,c)
  let P := changed f a A
  have hg := smooth_change f a A.zero P.zero (fun _ => rfl) hG
  obtain ⟨g,hg⟩ := (mem_iff P.u P.zero).mp hg
  refine ⟨a,d^2,g,?_⟩
  rw [← change_displacement c a d ha,he,map_mul,map_pow]
  exact congrArg (_ * ·) hg.symm

end Colmez.Local.Good
