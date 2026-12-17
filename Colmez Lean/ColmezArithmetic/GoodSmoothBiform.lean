import ColmezArithmetic.GoodSmoothQuadratic
import ColmezArithmetic.GoodSmoothBasis

/-!
# The biextension identities before rescaling
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Fixed

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {F G : MvPowerSeries I ℂ_[p]} {x y z a b : I → ℂ_[p]}

theorem SmoothRatio.rescale_action (h : SmoothRatio P F G) (hx : SmoothAction P x) :
    SmoothRatio P (rescale x F) (rescale x G) := by
  obtain ⟨U,hU,hu,rfl⟩ := h
  exact ⟨_,(rescale_origin _ _).trans hU,smooth_rescale hx hu,map_mul ..⟩

theorem smooth_biform_add (hf : F.constantCoeff = 1)
    (h : ∃ V, P.Comparison V ∧ Ordinary.Cube F V)
    (bx : Bounded x) (by' : Bounded y) (bz : Bounded z)
    (hx : SmoothAction P x) (hy : SmoothAction P y) (hz : SmoothAction P z) :
    SmoothRatio P (biform F (x+y) z) (biform F x z * biform F y z) := by
  obtain ⟨V,hV,hv⟩ := h
  obtain ⟨hv₀,hv'⟩ := comparison_diagonals hV bx by' bz hx hy hz
  have he := congrArg (fun G => subst (diagonals x y z) G) hv
  simp only [subst_mul (diagonals_admissible bx by' bz).has,pull_diagonals bx by' bz,
    zero_mul,one_mul,add_zero,zero_add] at he
  refine ⟨_,hv₀,hv',?_⟩
  have hu (t : I → ℂ_[p]) : IsUnit (rescale t F) :=
    isUnit_iff_constantCoeff.mpr (by simp [hf])
  apply (((hu (x+y)).mul (hu z)).mul (((hu x).mul (hu z)).mul ((hu y).mul (hu z)))).mul_right_cancel
  rw [← mul_assoc,biform_mul _ _ hf]
  have hs := congrArg (fun W => W * rescale z F) he
  calc
    _ = rescale (x+y+z) F * rescale x F * rescale y F * rescale z F * rescale z F := by ring
    _ = _ := hs
    _ = V.subst (diagonals x y z) * (rescale (x+y) F * rescale z F) *
        ((biform F x z * (rescale x F * rescale z F)) *
          (biform F y z * (rescale y F * rescale z F))) := by
        rw [biform_mul _ _ hf,biform_mul _ _ hf]
        ring
    _ = _ := by ring

theorem smooth_biform_adjoint (hf : F.constantCoeff = 1)
    (h : ∃ V, P.Comparison V ∧ Adjunction F V a b)
    (bx : Bounded x) (by' : Bounded y) (hx : SmoothAction P x) (hy : SmoothAction P y) :
    SmoothRatio P (biform F (a*x) y) (biform F x (b*y)) := by
  obtain ⟨V,hV,hv⟩ := h
  obtain ⟨hv₀,hv'⟩ := comparison_diagonals hV bx by' bx hx hy hx
  have he := congrArg (fun G => subst (diagonals x y x) G) hv
  simp only [subst_mul (diagonals_admissible bx by' bx).has,pull_diagonals bx by' bx,
    zero_mul,one_mul,add_zero,zero_add] at he
  refine ⟨_,hv₀,hv',?_⟩
  have hu (t : I → ℂ_[p]) : IsUnit (rescale t F) :=
    isUnit_iff_constantCoeff.mpr (by simp [hf])
  apply (((hu (a*x)).mul (hu y)).mul ((hu x).mul (hu (b*y)))).mul_right_cancel
  rw [← mul_assoc,biform_mul _ _ hf,← mul_assoc]
  calc
    _ = _ := he
    _ = V.subst (diagonals x y x) * (biform F x (b*y) * (rescale x F * rescale (b*y) F)) *
        (rescale (a*x) F * rescale y F) := by rw [biform_mul _ _ hf]; ring
    _ = _ := by ring

end Colmez.Local.Good
