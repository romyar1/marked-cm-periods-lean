import ColmezArithmetic.GoodSmoothBiform

/-!
# Similitudes from one rigidified theta comparison, including the dyadic case
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary Fixed

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {F : MvPowerSeries I ℂ_[p]} {a b q : I → ℂ_[p]}

theorem smooth_biform_nat (hf : F.constantCoeff = 1)
    (hc : ∃ V, P.Comparison V ∧ Ordinary.Cube F V) (hadd : SmoothAddition P)
    (bq : Bounded q) (hq : SmoothAction P q) (n : ℕ) :
    SmoothRatio P (biform F (n : I → ℂ_[p]) q) (biform F 1 q ^ n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,biform_zero _ hf,pow_zero]
    exact .refl _
  | succ n ih =>
    have ho : SmoothAction P 1 := by
      rw [show (1 : I → ℂ_[p]) = (fun _ => ((1 : ℕ) : ℂ_[p])) by funext i; simp]
      exact SmoothAction.natural hadd 1
    have hb : Bounded (n : I → ℂ_[p]) :=
      fun _ => IsUltrametricDist.norm_natCast_le_one ℂ_[p] n
    rw [Nat.cast_succ,pow_succ]
    exact (smooth_biform_add hf hc hb (fun _ => by simp) bq
      (SmoothAction.natural hadd n) ho hq).trans (ih.mul (.refl _))

/-- Pull the single theta identity back by a, transfer a across
the biextension by adjunction, and use the norm relation. -/
theorem smooth_refined_similitude (hf : F.constantCoeff = 1)
    (hc : ∃ V, P.Comparison V ∧ Ordinary.Cube F V) (hadd : SmoothAddition P)
    (bq : Bounded q) (hq : SmoothAction P q) (hr : SmoothRatio P F (biform F 1 q))
    (ba : Bounded a) (ha : SmoothAction P a)
    (hadj : ∃ V, P.Comparison V ∧ Adjunction F V a b) {n : ℕ} (hn : b*a = n) :
    SmoothRatio P (rescale a F) (F ^ n) := by
  have he := hr.rescale_action ha
  rw [rescale_biform _ _ hf,one_mul,biform_comm,mul_comm q a] at he
  have ht := smooth_biform_adjoint hf hadj bq ba hq ha
  rw [hn,biform_comm F q] at ht
  exact (he.trans ht).trans ((smooth_biform_nat hf hc hadd bq hq n).trans (hr.pow n).symm)

end Colmez.Local.Good
