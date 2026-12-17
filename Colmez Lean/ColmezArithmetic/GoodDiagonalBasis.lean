import ColmezArithmetic.GoodSmoothBasis

/-!
# Diagonal integral actions from finitely many generators
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary Tate.FormalInverse

variable {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    {p : ℕ} [Fact p.Prime] {P : Parameters I T p}

theorem smooth_diagonal_basis {R ι : Type} [CommRing R] [Fintype ι] (b : Module.Basis ι ℤ R)
    (f : I → R →+* valRingCp p) {w : R → I → ℂ_[p]} (he : ∀ z i, w z i = f i z)
    (ha : SmoothAddition P) {J : Matrix I T ℂ_[p]} (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1)
    (hb : ∀ j, SmoothAction P (w (b j))) (z : R) : SmoothAction P (w z) := by
  let v : R →+* (I → ℂ_[p]) := RingHom.pi fun q => (valRingCp p).subtype.comp (f q)
  have hv (x : R) : Fixed.Bounded (v x) := fun i => mem_valRingCp.mp (f i x).property
  have h (x : R) : v x = w x := funext fun i => (he x i).symm
  rw [← h]
  refine smooth_of_basis b v hv ha hj hj' (fun i => ?_) z
  rw [h]
  exact hb i

end Colmez.Local.Good
