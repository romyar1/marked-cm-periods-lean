import ColmezArithmetic.GoodSmoothRatio
import ColmezArithmetic.GoodSmoothDiagonal

/-!
# Rosati adjunction along the graph of a similitude
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Fixed

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {F : MvPowerSeries I ℂ_[p]} {a b : I → ℂ_[p]}

theorem smooth_adjoint_graph (h : ∃ V, P.Comparison V ∧ Adjunction F V a b)
    (ba : Bounded a) (ha : SmoothAction P a) (ho : SmoothAction P 1) :
    SmoothRatio P (rescale (a+a) F * F * rescale (b*a) F)
      (rescale (1+b*a) F * rescale a F * rescale a F) := by
  have bo : Bounded (1 : I → ℂ_[p]) := fun i => by simp
  obtain ⟨V,hV,hv⟩ := h
  obtain ⟨hv₀,hv'⟩ := comparison_diagonals hV bo ba bo ho ha ho
  refine ⟨_,hv₀,hv',?_⟩
  have he := congrArg (fun G => subst (diagonals 1 a 1) G) hv
  simp only [subst_mul (diagonals_admissible bo ba bo).has,pull_diagonals bo ba bo,
    zero_mul,one_mul,mul_one,add_zero,zero_add,rescale_one,RingHom.id_apply] at he
  simpa only [mul_assoc] using he

end Colmez.Local.Good
