import ColmezArithmetic.GoodSmoothQuadratic

/-!
# Multiplication by every integer in a rigidified symmetric frame
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary Fixed

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {F : MvPowerSeries I ℂ_[p]}

theorem SmoothSymmetric.multiple (h : SmoothSymmetric P F) (ha : SmoothAddition P)
    (hn : SmoothAction P (-1)) (n : ℕ) :
    SmoothRatio P (rescale (n : I → ℂ_[p]) F) (F ^ (n^2)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero,rescale_zero_apply,h.origin,map_one,zero_pow (by decide : 2 ≠ 0),pow_zero]
    exact .refl _
  | one =>
    rw [Nat.cast_one,rescale_one,RingHom.id_apply,one_pow,pow_one]
    exact .refl _
  | more n ih ih' =>
    have ho : SmoothAction P 1 := by
      rw [show (1 : I → ℂ_[p]) = (fun _ => ((1 : ℕ) : ℂ_[p])) by funext i; simp]
      exact SmoothAction.natural ha 1
    have hb : Bounded ((↑(n+1) : I → ℂ_[p])) :=
      fun _ => IsUltrametricDist.norm_natCast_le_one ℂ_[p] (n+1)
    have hc := h.parallelogram hb (fun i => by simp : Bounded (1 : I → ℂ_[p]))
      (SmoothAction.natural ha (n+1)) ho hn
    rw [← Nat.cast_succ, Nat.cast_succ n,add_sub_cancel_right,rescale_one,RingHom.id_apply] at hc
    apply SmoothRatio.cancel (H := F ^ (n^2)) _ (by simp [h.origin])
    refine ((SmoothRatio.refl _).mul ih.symm).trans (hc.trans ?_)
    have hm := (ih'.pow 2).mul (SmoothRatio.refl (F ^ 2))
    rw [← pow_mul,← pow_add] at hm
    rw [← pow_add,show (n+2)^2 + n^2 = (n+1)^2 * 2 + 2 by ring]
    exact hm

end Colmez.Local.Good
