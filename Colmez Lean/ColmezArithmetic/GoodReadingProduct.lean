import ColmezArithmetic.GoodReadingCopies
import ColmezArithmetic.GoodReadingPair

/-!
# The threefold Taylor comparison for transported formal points
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint Ordinary SmoothChart
open scoped MonoidalCategory

variable {I T : Type} [Fintype I] [Fintype T] {B : CommRingCat} {A : Over (Spec B)}
    {p : ℕ} [Fact p.Prime] {d : B ⟶ of (valRingCp p)}
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)

theorem TaylorPoint.threefold {t : disc d T ⟶ A}
    (x : (I → ℂ) → (Over.mk (Spec.map (complexBase d ξ)) ⟶ A))
    (hx : TaylorPoint (transported ξ hu t).left (fun w => (x w).left)) :
    TaylorPoint (transported ξ (triple_zero hu) (three t)).left
      (fun v => (lift (x (slice 0 v)) (lift (x (slice 1 v)) (x (slice 2 v)))).left) := by
  rw [transported_three ξ hu t]
  have hc (k : Fin 3) := TaylorPoint.copy (x := x) hx k
  exact TaylorPoint.pair (x := fun v => x (slice 0 v))
    (y := fun v => lift (x (slice 1 v)) (x (slice 2 v))) (hc 0)
    (TaylorPoint.pair (x := fun v => x (slice 1 v)) (y := fun v => x (slice 2 v)) (hc 1) (hc 2))

end Colmez.Local.FrameReading
