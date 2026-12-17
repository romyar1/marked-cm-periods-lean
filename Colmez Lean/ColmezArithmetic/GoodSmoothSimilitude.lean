import ColmezArithmetic.GoodSmoothMultiple
import ColmezArithmetic.GoodSmoothAdjoint
import ColmezArithmetic.GoodSmoothBasis

/-!
# Smooth similitude comparison from adjunction at every odd prime
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary Fixed Tate.FormalInverse

variable {I T : Type} [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {F : MvPowerSeries I ℂ_[p]}

private theorem cancel_similitude {R D N N' : MvPowerSeries I ℂ_[p]} {n : ℕ}
    (hF : F.constantCoeff = 1) (hR : R.constantCoeff = 1)
    (h : SmoothRatio P (D * F * N) (N' * R * R)) (hd : SmoothRatio P D (R ^ 4))
    (hn : SmoothRatio P N (F ^ (n^2))) (hn' : SmoothRatio P N' (F ^ ((n+1)^2))) :
    SmoothRatio P (R ^ 2) ((F ^ n) ^ 2) := by
  have hh := (((hd.mul (.refl F)).mul hn).symm.trans h).trans
    ((hn'.mul (.refl R)).mul (.refl R))
  apply SmoothRatio.cancel (H := R ^ 2 * (F * F ^ (n^2))) _ (by simp [hF,hR])
  have he : F ^ ((n+1)^2) = (F ^ n) ^ 2 * (F * F ^ (n^2)) := by
    rw [show (n+1)^2 = n*2 + (1+n^2) by ring,pow_add,pow_mul,pow_add,pow_one]
  rw [he] at hh
  rwa [show R ^ 2 * (R ^ 2 * (F * F ^ (n^2))) = R ^ 4 * F * F ^ (n^2) by ring,
    show (F ^ n) ^ 2 * (R ^ 2 * (F * F ^ (n^2))) =
      (F ^ n) ^ 2 * (F * F ^ (n^2)) * R * R by ring]

variable [Fintype I] [DecidableEq I] [DecidableEq T]
    {a b : I → ℂ_[p]} {J : Matrix I T ℂ_[p]}

/-- The squared comparison has no residue characteristic restriction. -/
theorem SmoothSymmetric.similitude_square (h : SmoothSymmetric P F) (hadd : SmoothAddition P)
    (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1)
    (ba : Bounded a) (ha : SmoothAction P a)
    (hadj : ∃ V, P.Comparison V ∧ Adjunction F V a b) {n : ℕ} (hn : b*a = n) :
    SmoothRatio P (rescale a F ^ 2) ((F ^ n) ^ 2) := by
  have hm := smooth_neg_one hadd hj hj'
  have hna : SmoothAction P (-a) := by simpa only [neg_one_mul] using hm.mul ha
  have ho : SmoothAction P 1 := by
    rw [show (1 : I → ℂ_[p]) = (fun _ => ((1 : ℕ) : ℂ_[p])) by funext i; simp]
    exact SmoothAction.natural hadd 1
  have hg := smooth_adjoint_graph hadj ba ha ho
  rw [hn,add_comm 1,← Nat.cast_succ] at hg
  exact cancel_similitude h.origin (by simp [h.origin]) hg (h.double ba ha hna)
    (h.multiple hadd hm n) (h.multiple hadd hm (n+1))

theorem SmoothSymmetric.similitude (h : SmoothSymmetric P F) (hadd : SmoothAddition P)
    (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1)
    (hp : p ≠ 2) (ba : Bounded a) (ha : SmoothAction P a)
    (hadj : ∃ V, P.Comparison V ∧ Adjunction F V a b) {n : ℕ} (hn : b*a = n) :
    SmoothRatio P (rescale a F) (F ^ n) := by
  have htwo : p.Coprime 2 := (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp
  exact (h.similitude_square hadd hj hj' ba ha hadj hn).root hj hj'
    (htwo.norm_natCast_eq_one ℂ_[p]) (by simp [h.origin]) (by simp [h.origin])

end Colmez.Local.Good
