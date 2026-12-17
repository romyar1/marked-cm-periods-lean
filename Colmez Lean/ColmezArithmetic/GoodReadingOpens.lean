import ColmezArithmetic.GoodReadingTransport
import ColmezArithmetic.GoodPointChart

/-!
# Lifting an open neighbourhood of the integral origin to three discs
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat
  CartesianMonoidalCategory SeriesPoint Ordinary SmoothChart
open scoped MonoidalCategory

variable {I : Type} {B : CommRingCat} {A : Over (Spec B)} [AddObj A]
    {R : Type} [CommRing R] [IsLocalRing R] {b : B ⟶ of R} {q : disc b I ⟶ A}

theorem in_open (hq : Based q) {V : A.left.Opens}
    (h : LandsIn (0 : Over.mk (Spec.map b) ⟶ A).left V) :
    LandsIn q.left V := by
  let φ := ofHom (constantCoeff (σ := I) (R := R))
  have hl : LandsIn (Spec.map φ ≫ q.left) V := by
    change LandsIn (origin b I ≫ q).left V
    rw [show origin b I ≫ q = 0 from hq]
    exact h
  have : IsLocalHom φ.hom := ⟨fun _ h => MvPowerSeries.isUnit_iff_constantCoeff.mpr h⟩
  rw [landsIn_iff_mem] at hl ⊢
  exact (Spec_closedPoint (f := φ)) ▸ hl

omit [IsLocalRing R] in
theorem three_based [Fintype I] (hq : Based q) : Based (three q) := by
  have ht (k : Fin 3) : origin b (Triple I) ≫ copyPoint q k = 0 :=
    hq.change (v := block k) (fun _ => by simp [block])
  unfold Based three
  rw [comp_lift,comp_lift,ht,ht,ht]
  ext <;> simp

theorem three_in_open [Fintype I] (hq : Based q) {V : (A ⊗ (A ⊗ A)).left.Opens}
    (h : LandsIn (0 : Over.mk (Spec.map b) ⟶ A ⊗ (A ⊗ A)).left V) :
    LandsIn (three q).left V :=
  in_open (three_based hq) h

end Colmez.Local.FrameReading
