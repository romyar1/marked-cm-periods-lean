import ColmezArithmetic.GoodClosed

/-!
# Reduction of the integral action to an integral basis
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse Filter Topology

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {u v : I → ℂ_[p]}

theorem SmoothAction.mul (hu : SmoothAction P u) (hv : SmoothAction P v) :
    SmoothAction P (u*v) := by
  intro i
  rw [← rescale_rescale]
  exact smooth_rescale hv (hu i)

variable [DecidableEq I] [DecidableEq T] {J : Matrix I T ℂ_[p]}

theorem smooth_neg_one (ha : SmoothAddition P) (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1) :
    SmoothAction P (-1) := by
  let a := fun (n : ℕ) (_ : I) => ((p ^ n - 1 : ℕ) : ℂ_[p])
  have he : Tendsto a atTop (𝓝 (-1 : I → ℂ_[p])) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (norm_p_lt_one (p := p) (F := ℂ_[p]))).sub_const 1
    have he' (n : ℕ) : a n j = (p : ℂ_[p]) ^ n - 1 := by
      rw [show a n j = ((p ^ n - 1 : ℕ) : ℂ_[p]) from rfl,Nat.cast_sub
        (one_le_pow₀ (Fact.out : p.Prime).one_le),Nat.cast_pow,Nat.cast_one]
    simp only [he',Pi.neg_apply,Pi.one_apply]
    simpa using h
  exact smoothAction_of_closure J hj hj' (mem_closure_of_tendsto he
    (Eventually.of_forall fun n => SmoothAction.natural ha (p ^ n - 1)))

theorem smooth_integer (ha : SmoothAddition P) (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1)
    (k : ℤ) : SmoothAction P (fun _ => (k : ℂ_[p])) := by
  cases k with
  | ofNat n => simpa using SmoothAction.natural ha n
  | negSucc n =>
    have h := (smooth_neg_one ha hj hj').mul (SmoothAction.natural ha (n+1))
    have he : (-1 : I → ℂ_[p]) * (fun _ => ((n+1 : ℕ) : ℂ_[p])) =
        (fun _ => (Int.negSucc n : ℂ_[p])) := by funext j; simp
    exact he ▸ h

/-- To test the full integer action it suffices to check the
endomorphisms in one integral basis. -/
theorem smooth_of_basis {R ι : Type} [CommRing R] [Fintype ι] (b : Module.Basis ι ℤ R)
    (v : R →+* (I → ℂ_[p])) (hv : ∀ z, Fixed.Bounded (v z))
    (ha : SmoothAddition P) (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1)
    (hb : ∀ j, SmoothAction P (v (b j))) (z : R) : SmoothAction P (v z) := by
  let a := fun j => b.repr z j • b j
  have hs (S : Finset ι) : SmoothAction P (v (∑ j ∈ S, a j)) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,map_zero]
      change SmoothAction P (fun _ => 0)
      simpa using SmoothAction.natural ha 0
    | @insert j S hjS ih =>
      rw [Finset.sum_insert hjS,map_add]
      have he : SmoothAction P (v (a j)) := by
        rw [show a j = _ from zsmul_eq_mul (b j) (b.repr z j),map_mul,map_intCast]
        exact (smooth_integer ha hj hj' _).mul (hb j)
      exact he.add ha ih (hv _) (hv _)
  simpa only [a,b.sum_repr] using hs Finset.univ

end Colmez.Local.Good
