import ColmezArithmetic.GoodSmoothRatio
import ColmezArithmetic.GoodSmoothDiagonal

/-!
# The square and parallelogram laws in the original smooth ring
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Fixed

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {F : MvPowerSeries I ℂ_[p]} {x y : I → ℂ_[p]}

structure SmoothSymmetric (P : Parameters I T p) (F : MvPowerSeries I ℂ_[p]) : Prop where
  origin : F.constantCoeff = 1
  cube : ∃ V, P.Comparison V ∧ Ordinary.Cube F V
  inverse : ∃ V, P.Comparison V ∧ Inversion F V

namespace SmoothSymmetric

theorem neg (h : SmoothSymmetric P F) (bx : Bounded x) (hx : SmoothAction P x) :
    SmoothRatio P (rescale (-x) F) (rescale x F) := by
  obtain ⟨V,hV,hv⟩ := h.inverse
  obtain ⟨hv₀,hv'⟩ := comparison_diagonals hV bx bx bx hx hx hx
  refine ⟨_,hv₀,hv',?_⟩
  have he := congrArg (fun G => subst (diagonals x x x) G) hv
  simpa only [subst_mul (diagonals_admissible bx bx bx).has,pull_diagonals bx bx bx,
    zero_mul,one_mul,neg_mul,add_zero] using he

theorem parallelogram (h : SmoothSymmetric P F) (bx : Bounded x) (by' : Bounded y)
    (hx : SmoothAction P x) (hy : SmoothAction P y) (hn : SmoothAction P (-y)) :
    SmoothRatio P (rescale (x + y) F * rescale (x - y) F)
      ((rescale x F) ^ 2 * (rescale y F) ^ 2) := by
  have bn : Bounded (-y) := fun i => by rw [Pi.neg_apply,norm_neg]; exact by' i
  obtain ⟨V,hV,hv⟩ := h.cube
  obtain ⟨hv₀,hv'⟩ := comparison_diagonals hV bx by' bn hx hy hn
  have he := congrArg (fun G => subst (diagonals x y (-y)) G) hv
  simp only [subst_mul (diagonals_admissible bx by' bn).has,pull_diagonals bx by' bn,
    zero_mul,one_mul,add_zero,zero_add,add_neg_cancel,add_neg_cancel_right,
    rescale_zero_apply,h.origin,map_one,mul_one] at he
  have hc : SmoothRatio P (rescale x F * rescale x F * rescale y F * rescale (-y) F)
      (rescale (x + y) F * rescale (x - y) F) :=
    ⟨_,hv₀,hv',by rw [he,mul_assoc,sub_eq_add_neg]⟩
  refine hc.symm.trans ?_
  rw [sq,sq,← mul_assoc]
  exact (SmoothRatio.refl _).mul (h.neg by' hy)

theorem double (h : SmoothSymmetric P F) (bx : Bounded x)
    (hx : SmoothAction P x) (hn : SmoothAction P (-x)) :
    SmoothRatio P (rescale (x+x) F) (rescale x F ^ 4) := by
  have he := h.parallelogram bx bx hx hx hn
  rwa [sub_self,rescale_zero_apply,h.origin,map_one,mul_one,← pow_add] at he

end SmoothSymmetric

end Colmez.Local.Good
