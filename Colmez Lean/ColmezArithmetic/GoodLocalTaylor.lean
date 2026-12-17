import ColmezArithmetic.GoodLocalDisc
import ColmezArithmetic.GoodLocalConstant

/-!
# Reading the Taylor point after extension to the valuation ring
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint
open scoped MonoidalCategory

variable {B : CommRingCat} {A : Over (Spec B)} [AddObj A] {p : ℕ} [Fact p.Prime]
    {I T : Type} [Fintype I] [Fintype T] {b : B ⟶ of (valRingCp p)}
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)

omit [Fintype I] in
theorem extend_transport (q : disc b T ⟶ A) :
    (transported ξ hu (extendDisc q)).left =
      (lift (transported ξ hu q) (changeToComplex b ξ hu ≫ discBase b T)).left := by
  unfold transported
  rw [← comp_lift,Over.comp_left,Over.comp_left,extendDisc_eq]
  rfl

omit [Fintype I] in
theorem transport_base :
    (changeToComplex b ξ hu ≫ discBase b T).left =
      specMap C ≫ (scalarPoint ξ b).left := by
  change specMap (toComplex ξ hu) ≫ specMap C = specMap C ≫ specMap (complexScalar ξ)
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (toComplex_C ξ hu)))

theorem TaylorPoint.extend {q : disc b T ⟶ A}
    {x : (I → ℂ) → (Over.mk (Spec.map (complexBase b ξ)) ⟶ A)}
    (hx : TaylorPoint (transported ξ hu q).left (fun w => (x w).left)) :
    TaylorPoint (transported ξ hu (extendDisc q)).left (fun w => (lift (x w) (scalarPoint ξ b)).left) := by
  rw [extend_transport]
  apply TaylorPoint.pair (x := x) (y := fun _ => scalarPoint ξ b) hx
  rw [transport_base]
  exact TaylorPoint.constant _


end Colmez.Local.FrameReading
